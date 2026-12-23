/**
 * note2.js - 2D Canvas & Note Application Controller
 * 
 * [설계 아키텍처]
 * Phase 1: Viewport & Grid (Pan, Zoom, Coordinate System)
 * Phase 2: In-Memory Data Store & Element Rendering (Node & Edge)
 * Phase 3: Selection Manager & Transforms (Multi Drag, Resize, Marquee)
 * Phase 4: History Management & Deletion
 * Phase 5: Add Mode & Creation Tools (Node & Edge Creation)
 * Phase 6: Rich Text & LaTeX Renderer Integration
 * Phase 7: Local File Sync (File System Access API & IndexedDB)
 */

(function () {
    'use strict';

    // =========================================================================
    // 1. 상수 및 전역 설정 (Constants & Configurations)
    // =========================================================================
    const CONFIG = {
        DEFAULT_GRID_SIZE_EM: 200,      // 초기 그리드 너비/높이 (em)
        DEFAULT_CELL_SIZE_PX: 32,       // 1em 당 픽셀 (2em = 32px 기준)
        MIN_SCALE: 0.25,                // 최소 배율 (50%, 기준 scale 0.5 = 100%)
        MAX_SCALE: 1.0,                 // 최대 배율 (200%)
        DEFAULT_SCALE: 0.5 / Math.pow(1.1, 3), // 기본 배율 (~0.3756, 75%)
        ZOOM_FACTOR: 1.1,               // 줌 배율 단계 승수
        TOOLTIP_HIDE_DELAY_MS: 1000,    // 툴팁 자동 숨김 시간
        DEFAULT_NODE_WIDTH_EM: 18,      // 신규 노드 기본 너비 (em)
        DEFAULT_NODE_HEIGHT_EM: 10      // 신규 노드 기본 높이 (em)
    };

    // 규격화된 배율 단계 (scale 0.5 = 100% 기준, 1.1배 비율 고정)
    const ZOOM_STEPS = [
        0.25,                   // 50%
        0.5 / Math.pow(1.1, 6), // ~56%
        0.5 / Math.pow(1.1, 5), // ~62%
        0.5 / Math.pow(1.1, 4), // ~68%
        0.5 / Math.pow(1.1, 3), // ~75%
        0.5 / Math.pow(1.1, 2), // ~83%
        0.5 / 1.1,              // ~91%
        0.5,                    // 100% (기준)
        0.5 * 1.1,              // 110%
        0.5 * Math.pow(1.1, 2), // 121%
        0.5 * Math.pow(1.1, 3), // 133%
        0.5 * Math.pow(1.1, 4), // 146%
        0.5 * Math.pow(1.1, 5), // 161%
        0.5 * Math.pow(1.1, 6), // 177%
        1.0                     // 200%
    ];

    function getNextZoomStep(currentScale, isZoomIn) {
        const EPSILON = 0.0001;
        if (isZoomIn) {
            const next = ZOOM_STEPS.find(s => s > currentScale + EPSILON);
            return next !== undefined ? next : ZOOM_STEPS[ZOOM_STEPS.length - 1];
        } else {
            for (let i = ZOOM_STEPS.length - 1; i >= 0; i--) {
                if (ZOOM_STEPS[i] < currentScale - EPSILON) {
                    return ZOOM_STEPS[i];
                }
            }
            return ZOOM_STEPS[0];
        }
    }

    function getClosestZoomStep(targetScale) {
        let closest = ZOOM_STEPS[0];
        let minDiff = Math.abs(targetScale - closest);
        for (let i = 1; i < ZOOM_STEPS.length; i++) {
            const diff = Math.abs(targetScale - ZOOM_STEPS[i]);
            if (diff < minDiff) {
                minDiff = diff;
                closest = ZOOM_STEPS[i];
            }
        }
        return closest;
    }

    // =========================================================================
    // 2. KaTeX 수식 변환 및 텍스트 직렬화 유틸리티 (LaTeX & KaTeX Utils)
    // =========================================================================
    function escapeHtmlAttr(str) {
        return (str || '')
            .replace(/&/g, '&amp;')
            .replace(/"/g, '&quot;')
            .replace(/'/g, '&#39;')
            .replace(/</g, '&lt;')
            .replace(/>/g, '&gt;');
    }

    function unescapeHtmlEntities(str) {
        if (!str) return '';
        return str
            .replace(/&amp;/g, '&')
            .replace(/&lt;/g, '<')
            .replace(/&gt;/g, '>')
            .replace(/&quot;/g, '"')
            .replace(/&#39;/g, "'");
    }

    // =========================================================================
    // KaTeX 환경(\begin{aligned}[t] 등) 수직 정렬([t], [b], [c]) 전/후처리 유틸리티
    // =========================================================================
    const TABLE_ENV_REGEX = /\\begin\{(aligned|alignedat|gathered|array|matrix|pmatrix|bmatrix|Bmatrix|vmatrix|Vmatrix|smallmatrix|cases|rcases|dcases)\}(?:\s*\[([tbc])\])?/g;

    function extractEnvValign(latex) {
        if (!latex) return { cleanedLatex: '', alignments: [], hasValignOption: false };
        const alignments = [];
        let hasValignOption = false;
        const cleanedLatex = latex.replace(TABLE_ENV_REGEX, (match, envName, pos) => {
            const val = pos || 'c';
            if (val === 't' || val === 'b') {
                hasValignOption = true;
            }
            alignments.push({ envName, pos: val });
            return `\\begin{${envName}}`;
        });
        return { cleanedLatex, alignments, hasValignOption };
    }

    function applyEnvValignToKaTeXHtml(html, alignments) {
        if (!alignments || !alignments.some(a => a.pos === 't' || a.pos === 'b') || typeof document === 'undefined') {
            return html;
        }

        const temp = document.createElement('div');
        temp.innerHTML = html;

        const mtables = temp.querySelectorAll('.mtable');
        mtables.forEach((mtable, idx) => {
            const alignInfo = alignments[idx];
            if (!alignInfo || (alignInfo.pos !== 't' && alignInfo.pos !== 'b')) return;

            const { pos } = alignInfo;
            mtable.setAttribute('data-valign', pos);

            const cols = mtable.querySelectorAll(':scope > [class*="col-align-"]');
            let pstrutH = 3.0; // KaTeX 기본 3.0em
            let minRowTop = Infinity;  // 첫 번째 줄의 top (가장 작은 음수 값)
            let maxRowTop = -Infinity; // 마지막 줄의 top (가장 큰 값)

            cols.forEach(col => {
                const vlistT = col.querySelector(':scope > .vlist-t2, :scope > .vlist-t');
                if (!vlistT) return;

                const mainVlist = vlistT.querySelector(':scope > .vlist-r:first-child > .vlist');
                if (!mainVlist) return;

                const pstrut = mainVlist.querySelector('.pstrut');
                if (pstrut && pstrut.style.height) {
                    const h = parseFloat(pstrut.style.height);
                    if (!isNaN(h)) pstrutH = h;
                }

                Array.from(mainVlist.children).forEach(rowWrapper => {
                    if (rowWrapper.style && rowWrapper.style.top) {
                        const topVal = parseFloat(rowWrapper.style.top);
                        if (!isNaN(topVal)) {
                            if (topVal < minRowTop) minRowTop = topVal;
                            if (topVal > maxRowTop) maxRowTop = topVal;
                        }
                    }
                });
            });

            if (!isFinite(minRowTop) || !isFinite(maxRowTop)) return;

            // shiftEm > 0 이면 수식이 아래로 내려감 ([t]), shiftEm < 0 이면 수식이 위로 올라감 ([b])
            const shiftEm = pos === 't' ? -(minRowTop + pstrutH) : -(maxRowTop + pstrutH);
            if (Math.abs(shiftEm) < 1e-4) return;

            // 1. 각 열(Column) 내부의 실제 박스 높이(Ascent)와 깊이(Depth)를 직접 재조정 (상단/하단 빈 여백 완전 제거)
            cols.forEach(col => {
                const vlistT = col.querySelector(':scope > .vlist-t2, :scope > .vlist-t');
                if (!vlistT) return;

                const mainVlist = vlistT.querySelector(':scope > .vlist-r:first-child > .vlist');
                const depthVlist = vlistT.querySelector(':scope > .vlist-r:nth-child(2) > .vlist');

                if (mainVlist && mainVlist.style.height) {
                    const origAscent = parseFloat(mainVlist.style.height) || 0;
                    // [t]일 때 상단 높이를 첫 줄 높이(origAscent - shiftEm)로 즉시 축소
                    const newAscent = Math.max(0, origAscent - shiftEm);
                    mainVlist.style.height = `${newAscent.toFixed(4)}em`;

                    // 내부 행들의 좌표도 축소된 mainVlist 높이에 맞춰 이동
                    Array.from(mainVlist.children).forEach(rowWrapper => {
                        if (rowWrapper.style && rowWrapper.style.top) {
                            const origTop = parseFloat(rowWrapper.style.top);
                            if (!isNaN(origTop)) {
                                rowWrapper.style.top = `${(origTop + shiftEm).toFixed(4)}em`;
                            }
                        }
                    });
                }

                if (depthVlist && depthVlist.style.height) {
                    const origDepth = parseFloat(depthVlist.style.height) || 0;
                    // [t]일 때 내려간 만큼 하단 깊이를 늘리고, [b]일 때 하단 깊이를 축소
                    const newDepth = Math.max(0, origDepth + shiftEm);
                    depthVlist.style.height = `${newDepth.toFixed(4)}em`;
                }
            });

            // 2. 외부 .base의 .strut 높이(total height)와 vertical-align(depth) 동기화
            const base = mtable.closest('.base');
            if (base) {
                const strut = base.querySelector(':scope > .strut');
                if (strut && strut.style) {
                    const origTotalH = parseFloat(strut.style.height) || 0;
                    const origValign = parseFloat(strut.style.verticalAlign) || 0; // 음수값 (-depth)
                    const origAscent = origTotalH + origValign;
                    const origDepth = -origValign;

                    const newAscent = Math.max(0.7, origAscent - shiftEm);
                    const newDepth = Math.max(0, origDepth + shiftEm);

                    strut.style.height = `${(newAscent + newDepth).toFixed(4)}em`;
                    strut.style.verticalAlign = `${(-newDepth).toFixed(4)}em`;
                }
            }
        });

        return temp.innerHTML;
    }

    function prepareLatexForRender(latex, isDisplay = false) {
        if (!latex) return '';
        if (isDisplay) return latex;
        const trimmed = latex.trim();
        if (trimmed.startsWith('\\newcommand') || trimmed.startsWith('\\def') || trimmed.startsWith('\\displaystyle')) {
            return latex;
        }
        return '\\displaystyle ' + latex;
    }

    const mathRenderCache = new Map();
    const MAX_MATH_CACHE = 1500;

    function renderLatexToHtml(latex, isDisplay = false) {
        if (!latex) return '';
        const cacheKey = (isDisplay ? 'D:' : 'I:') + latex;
        if (mathRenderCache.has(cacheKey)) {
            return mathRenderCache.get(cacheKey);
        }

        let result = '';
        if (typeof katex !== 'undefined') {
            try {
                // 1. [t], [b], [c] 옵션 추출 및 KaTeX 파서용 정리
                const { cleanedLatex, alignments, hasValignOption } = extractEnvValign(latex);
                const expr = prepareLatexForRender(cleanedLatex, isDisplay);

                result = katex.renderToString(expr, {
                    displayMode: isDisplay,
                    throwOnError: false,
                    trust: true
                });

                // 2. aligned 및 gathered 환경 식별 (array 제외하여 수직 중심 보정 클래스 부여)
                const hasAlignedOrGathered = /\\begin\{(?:aligned|alignedat|gathered)\}/.test(expr);
                const hasArray = /\\begin\{array\}/.test(expr);
                if (hasAlignedOrGathered && !hasArray) {
                    result = result.replace(/class="([^"]*katex[^"]*)"/, 'class="$1 katex-multiline-env"');
                }

                // 3. 추출된 [t], [b] 수직 정렬 계산 및 적용 (옵션이 있을 때만 실행)
                if (hasValignOption) {
                    result = applyEnvValignToKaTeXHtml(result, alignments);
                }
            } catch (e) {
                console.error('KaTeX render error:', e);
                result = escapeHtmlAttr(latex);
            }
        } else {
            result = escapeHtmlAttr(latex);
        }

        if (mathRenderCache.size >= MAX_MATH_CACHE) {
            const firstKey = mathRenderCache.keys().next().value;
            mathRenderCache.delete(firstKey);
        }
        mathRenderCache.set(cacheKey, result);
        return result;
    }

    const tikzRenderCache = new Map();
    const MAX_TIKZ_CACHE = 500;

    // =========================================================================
    // 2-B. TikZ 그래프 변환 유틸리티 (좌표 1 = 1em 고정 배율)
    // =========================================================================
    function convertTikzToSvg(tikzCode) {
        if (!tikzCode || !tikzCode.trim()) return '';

        let raw = tikzCode.trim();
        // 주석(%) 제거
        raw = raw.replace(/(?<!\\)%.*$/gm, '');

        if (!raw.includes('\\begin{tikzpicture}')) {
            raw = `\\begin{tikzpicture}\n${raw}\n\\end{tikzpicture}`;
        }

        raw = raw
            .replace(/<[^>]*>/g, ' ')
            .replace(/&gt;/g, '>')
            .replace(/&lt;/g, '<')
            .replace(/&amp;/g, '&')
            .replace(/&nbsp;|\u00a0/g, ' ');

        let hash = 0;
        for (let i = 0; i < raw.length; i++) {
            hash = ((hash << 5) - hash) + raw.charCodeAt(i);
            hash |= 0;
        }
        const svgId = 'tikz-' + Math.abs(hash);

        const envMatch = raw.match(/\\begin\{tikzpicture\}\s*(\[[^\]]*\])?/);
        const envOptions = envMatch && envMatch[1] ? envMatch[1] : '';

        // 기준: 좌표 1 = 1em (EM = 32px 내부 렌더링 해상도)
        const EM = 32;

        function parseUnit(valStr, defaultVal = 1 * EM) {
            if (!valStr) return defaultVal;
            valStr = valStr.trim().toLowerCase();
            if (valStr.endsWith('em')) return (parseFloat(valStr) || 1) * EM;
            if (valStr.endsWith('ex')) return (parseFloat(valStr) || 1) * 0.5 * EM;
            if (valStr.endsWith('px')) return parseFloat(valStr) || defaultVal;
            if (valStr.endsWith('cm')) return (parseFloat(valStr) || 1) * 37.8;
            if (valStr.endsWith('mm')) return (parseFloat(valStr) || 1) * 3.78;
            if (valStr.endsWith('pt')) return (parseFloat(valStr) || 1) * 1.33;
            if (valStr.endsWith('in')) return (parseFloat(valStr) || 1) * 96;
            const num = parseFloat(valStr);
            return isNaN(num) ? defaultVal : num * EM;
        }

        const scaleMatch = envOptions.match(/scale\s*=\s*([\d.]+)/);
        const globalScale = scaleMatch ? parseFloat(scaleMatch[1]) : 1;

        const xMatch = envOptions.match(/\bx\s*=\s*([^,\]]+)/);
        const yMatch = envOptions.match(/\by\s*=\s*([^,\]]+)/);

        // 기본 좌표 단위: 1em 고정 (EM = 32px)
        const scaleX = parseUnit(xMatch ? xMatch[1] : null, 1 * EM) * globalScale;
        const scaleY = parseUnit(yMatch ? yMatch[1] : null, 1 * EM) * globalScale;

        const contentMatch = raw.match(/\\begin\{tikzpicture\}\s*(?:\[[^\]]*\])?([\s\S]*?)\\end\{tikzpicture\}/);
        if (!contentMatch) return '';
        const body = contentMatch[1];

        let svgElements = [];
        let usedColors = new Set(['black', 'currentColor']);
        let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;

        function updateBounds(x, y) {
            if (isNaN(x) || isNaN(y)) return;
            if (x < minX) minX = x;
            if (x > maxX) maxX = x;
            if (y < minY) minY = y;
            if (y > maxY) maxY = y;
        }

        const namedCoords = new Map();

        function parseCoord(coordStr, refPt = null, doUpdateBounds = true) {
            if (!coordStr) return null;
            coordStr = coordStr.trim();

            // 명명된 좌표: (A)
            const nameMatch = coordStr.match(/^\(([a-zA-Z0-9_\-]+)\)$/);
            if (nameMatch && namedCoords.has(nameMatch[1])) {
                const pt = namedCoords.get(nameMatch[1]);
                if (doUpdateBounds) updateBounds(pt.x, pt.y);
                return { x: pt.x, y: pt.y };
            }

            // 극좌표: (deg : r)
            const polarMatch = coordStr.match(/\(\s*(-?[\d.]+)\s*:\s*(-?[\d.]+[a-zA-Z%]*)\s*\)/);
            if (polarMatch) {
                const angleDeg = parseFloat(polarMatch[1]);
                const angleRad = (angleDeg * Math.PI) / 180;
                const rVal = polarMatch[2];
                const r = /[a-zA-Z%]/.test(rVal.replace(/^-?[\d.]+/, '')) ? parseUnit(rVal, scaleX) : parseFloat(rVal) * scaleX;
                let x = r * Math.cos(angleRad);
                let y = -r * Math.sin(angleRad);
                if (refPt) {
                    x += refPt.x;
                    y += refPt.y;
                }
                if (doUpdateBounds) updateBounds(x, y);
                return { x, y };
            }

            // 직교 좌표: (x, y)
            const m = coordStr.match(/\(\s*(-?[\d.]+[a-zA-Z%]*)\s*,\s*(-?[\d.]+[a-zA-Z%]*)\s*\)/);
            if (m) {
                const xVal = m[1];
                const yVal = m[2];
                const hasXUnit = /[a-zA-Z%]/.test(xVal.replace(/^-?[\d.]+/, ''));
                const hasYUnit = /[a-zA-Z%]/.test(yVal.replace(/^-?[\d.]+/, ''));
                let x = (hasXUnit ? parseUnit(xVal, scaleX) : parseFloat(xVal) * scaleX);
                let y = -(hasYUnit ? parseUnit(yVal, scaleY) : parseFloat(yVal) * scaleY);
                if (refPt) {
                    x += refPt.x;
                    y += refPt.y;
                }
                if (doUpdateBounds) updateBounds(x, y);
                return { x, y };
            }
            return null;
        }

        const knownColors = [
            'red', 'blue', 'green', 'yellow', 'orange', 'purple', 'violet',
            'cyan', 'magenta', 'gray', 'darkgray', 'brown', 'pink', 'black',
            'teal', 'olive', 'lime'
        ];

        // Semicolon 분리 (단, 중괄호 {} 내부의 세미콜론은 분리하지 않음)
        const statements = [];
        let curStmt = '';
        let braceDepth = 0;
        for (let i = 0; i < body.length; i++) {
            const ch = body[i];
            if (ch === '{') braceDepth++;
            else if (ch === '}') braceDepth--;
            if (ch === ';' && braceDepth === 0) {
                if (curStmt.trim()) statements.push(curStmt.trim());
                curStmt = '';
            } else {
                curStmt += ch;
            }
        }
        if (curStmt.trim()) statements.push(curStmt.trim());

        statements.forEach(stmt => {
            stmt = stmt.trim();
            if (!stmt) return;

            // 1. \coordinate (A) at (x,y);
            const coordDefMatch = stmt.match(/^\\?coordinate\s*(?:\[[^\]]*\])?\s*\(([a-zA-Z0-9_\-]+)\)\s*at\s*(\([^\)]+\))/i);
            if (coordDefMatch) {
                const pt = parseCoord(coordDefMatch[2], null, false);
                if (pt) {
                    namedCoords.set(coordDefMatch[1], pt);
                }
                return;
            }

            let stroke = 'currentColor';
            let fill = 'none';
            let strokeWidth = 1.4; // 1em 기준 가독성 좋은 선 두께
            let strokeDash = '';
            let markerStart = '';
            let markerEnd = '';

            const cmdMatch = stmt.match(/^\\?(?:draw|fill|filldraw|node)\s*(?:\[([^\]]+)\])?/i);
            const options = cmdMatch && cmdMatch[1] ? cmdMatch[1] : '';

            // 색상 감지
            for (const col of knownColors) {
                if (options.includes(col)) {
                    stroke = col;
                    usedColors.add(col);
                    if (stmt.startsWith('\\fill')) fill = col;
                    break;
                }
            }

            // fill= 및 draw= 명시 옵션
            const fillOptMatch = options.match(/fill\s*=\s*([a-zA-Z0-9_#]+)/);
            if (fillOptMatch) {
                fill = fillOptMatch[1];
                usedColors.add(fill);
            } else if (stmt.startsWith('\\fill') && fill === 'none') {
                fill = stroke !== 'currentColor' ? stroke : '#bbb';
            }

            const drawOptMatch = options.match(/draw\s*=\s*([a-zA-Z0-9_#]+)/);
            if (drawOptMatch) {
                stroke = drawOptMatch[1];
                usedColors.add(stroke);
            }

            if (options.includes('ultra thin')) strokeWidth = 0.5;
            else if (options.includes('very thin')) strokeWidth = 0.8;
            else if (options.includes('thin')) strokeWidth = 1.1;
            else if (options.includes('semithick')) strokeWidth = 1.8;
            else if (options.includes('thick')) strokeWidth = 2.4;
            else if (options.includes('very thick')) strokeWidth = 3.2;
            else if (options.includes('ultra thick')) strokeWidth = 4.2;

            if (options.includes('dashed')) strokeDash = 'stroke-dasharray="5,5"';
            if (options.includes('dotted')) strokeDash = 'stroke-dasharray="2,2"';

            const markerCol = stroke === 'currentColor' ? 'black' : stroke;
            usedColors.add(markerCol);
            const markerUrl = `${svgId}-arrow-${markerCol}`;

            if (options.includes('<->')) {
                markerStart = `marker-start="url(#${markerUrl})"`;
                markerEnd = `marker-end="url(#${markerUrl})"`;
            } else if (options.includes('->') || options.includes('-latex')) {
                markerEnd = `marker-end="url(#${markerUrl})"`;
            } else if (options.includes('<-') || options.includes('latex-')) {
                markerStart = `marker-start="url(#${markerUrl})"`;
            }

            // shorten 옵션
            let shortenStart = 0;
            let shortenEnd = 0;
            const shortenStartMatch = options.match(/shorten\s*<\s*=\s*([^,\]]+)/);
            if (shortenStartMatch) shortenStart = parseUnit(shortenStartMatch[1], 0);
            const shortenEndMatch = options.match(/shorten\s*>\s*=\s*([^,\]]+)/);
            if (shortenEndMatch) shortenEnd = parseUnit(shortenEndMatch[1], 0);
            const shortenBothMatch = options.match(/\bshorten\s*=\s*([^,\]]+)/);
            if (shortenBothMatch) {
                shortenStart = parseUnit(shortenBothMatch[1], 0);
                shortenEnd = shortenStart;
            }

            // 좌표 추출
            const rawCoordMatches = stmt.match(/\(\s*-?[\d.]+[a-zA-Z%]*\s*,\s*-?[\d.]+[a-zA-Z%]*\s*\)|\([a-zA-Z0-9_\-]+\)|\(\s*-?[\d.]+\s*:\s*-?[\d.]+[a-zA-Z%]*\s*\)/g) || [];
            const pathCoords = rawCoordMatches.map(c => parseCoord(c)).filter(p => p !== null);

            // 2. node 파싱 (단독 \node 또는 경로 상의 -- node[...] {label} --)
            function findMatchingBrace(str, startIndex) {
                let depth = 0;
                let openIdx = -1;
                for (let i = startIndex; i < str.length; i++) {
                    if (str[i] === '{') {
                        if (depth === 0) openIdx = i;
                        depth++;
                    } else if (str[i] === '}') {
                        depth--;
                        if (depth === 0 && openIdx !== -1) {
                            return { open: openIdx, close: i, content: str.substring(openIdx + 1, i) };
                        }
                    }
                }
                return null;
            }

            const nodeRegex = /(?:\\node|node)\s*(?:\[([^\]]*)\])?\s*(?:\([^\)]*\))?\s*(?:at\s*(\([^\)]+\)))?/g;
            let nodeMatch;
            let inlineNodeFound = false;

            while ((nodeMatch = nodeRegex.exec(stmt)) !== null) {
                const braceInfo = findMatchingBrace(stmt, nodeRegex.lastIndex);
                if (!braceInfo) continue;
                nodeRegex.lastIndex = braceInfo.close + 1;

                inlineNodeFound = true;
                const nodeOpts = nodeMatch[1] || '';
                let pt = null;

                let isPathNode = false;
                if (nodeMatch[2]) {
                    pt = parseCoord(nodeMatch[2]);
                } else if (pathCoords.length >= 2) {
                    isPathNode = true;
                    let posRatio = 0.5;
                    const posMatch = nodeOpts.match(/pos\s*=\s*([\d.]+)/);
                    if (posMatch) posRatio = parseFloat(posMatch[1]);
                    else if (nodeOpts.includes('at start')) posRatio = 0.0;
                    else if (nodeOpts.includes('at end')) posRatio = 1.0;
                    else if (nodeOpts.includes('near start')) posRatio = 0.25;
                    else if (nodeOpts.includes('near end')) posRatio = 0.75;

                    const pStart = pathCoords[0];
                    const pEnd = pathCoords[pathCoords.length - 1];
                    pt = {
                        x: pStart.x + (pEnd.x - pStart.x) * posRatio,
                        y: pStart.y + (pEnd.y - pStart.y) * posRatio
                    };
                } else if (pathCoords.length > 0) {
                    pt = pathCoords[pathCoords.length - 1];
                }

                if (pt) {
                    let rawLabel = braceInfo.content.trim();
                    let offsetX = 0;
                    let offsetY = 0;

                    if (nodeOpts.includes('above')) offsetY -= 0.55 * EM;
                    if (nodeOpts.includes('below')) offsetY += 0.55 * EM;
                    if (nodeOpts.includes('left')) offsetX -= 0.65 * EM;
                    if (nodeOpts.includes('right')) offsetX += 0.65 * EM;

                    const xshiftMatch = nodeOpts.match(/xshift\s*=\s*([^,\]]+)/);
                    const yshiftMatch = nodeOpts.match(/yshift\s*=\s*([^,\]]+)/);
                    if (xshiftMatch) offsetX += parseUnit(xshiftMatch[1], scaleX);
                    if (yshiftMatch) offsetY -= parseUnit(yshiftMatch[1], scaleY);

                    const finalX = pt.x + offsetX;
                    const finalY = pt.y + offsetY;

                    // 라벨 크기에 맞춘 컴팩트한 바운딩 박스 계산 (과도한 상단/좌측 여백 방지)
                    const cleanLabel = rawLabel.replace(/\$|\\mathrm|\\scriptstyle|\\mathbf|\\mathit|\{|\}/g, '').trim();
                    const charCount = Math.max(1, cleanLabel.length);
                    const halfW = Math.min(45, Math.max(8, charCount * 4.5 + 4));
                    const halfH = 9;
                    updateBounds(finalX - halfW, finalY - halfH);
                    updateBounds(finalX + halfW, finalY + halfH);

                    // 수식 $...$ 가 포함된 경우 KaTeX로 수식 변환
                    let processedLabel = rawLabel;
                    if (typeof katex !== 'undefined' && /\$([\s\S]+?)\$/.test(rawLabel)) {
                        processedLabel = rawLabel.replace(/\$([\s\S]+?)\$/g, (m, math) => {
                            try {
                                return katex.renderToString(math, { displayMode: false, throwOnError: false });
                            } catch (e) {
                                return m;
                            }
                        });
                    }

                    const fontSize = isPathNode ? '0.9em' : '1em';
                    svgElements.push(`
                    <foreignObject x="${finalX - 60}" y="${finalY - 20}" width="120" height="40" style="overflow:visible; pointer-events:none;">
                        <div xmlns="http://www.w3.org/1999/xhtml" style="display:flex; justify-content:center; align-items:center; width:100%; height:100%; font-size:${fontSize}; color:${stroke === 'currentColor' ? 'var(--color-z)' : stroke}; line-height:1; font-family:'LeeSeoyun','이서윤체',serif;">
                            ${processedLabel}
                        </div>
                    </foreignObject>`);
                }
            }

            if (stmt.startsWith('\\node') && inlineNodeFound) {
                return;
            }

            // 3. grid: (x1, y1) grid (x2, y2)
            if (stmt.includes('grid')) {
                const gridMatch = stmt.match(/(\([^\)]+\))\s*grid\s*(?:\[[^\]]*\])?\s*(\([^\)]+\))/);
                if (gridMatch) {
                    const p1 = parseCoord(gridMatch[1]);
                    const p2 = parseCoord(gridMatch[2]);
                    if (p1 && p2) {
                        const stepMatch = options.match(/step\s*=\s*([^,\]]+)/);
                        const stepPx = stepMatch ? parseUnit(stepMatch[1], scaleX) : (1 * EM);
                        const minGridX = Math.min(p1.x, p2.x);
                        const maxGridX = Math.max(p1.x, p2.x);
                        const minGridY = Math.min(p1.y, p2.y);
                        const maxGridY = Math.max(p1.y, p2.y);

                        let gridLines = '';
                        for (let gx = minGridX; gx <= maxGridX + 0.1; gx += stepPx) {
                            gridLines += `<line x1="${gx}" y1="${minGridY}" x2="${gx}" y2="${maxGridY}" stroke="${stroke}" stroke-width="${strokeWidth}" ${strokeDash} />`;
                        }
                        for (let gy = minGridY; gy <= maxGridY + 0.1; gy += stepPx) {
                            gridLines += `<line x1="${minGridX}" y1="${gy}" x2="${maxGridX}" y2="${gy}" stroke="${stroke}" stroke-width="${strokeWidth}" ${strokeDash} />`;
                        }
                        updateBounds(minGridX, minGridY);
                        updateBounds(maxGridX, maxGridY);
                        svgElements.push(`<g opacity="0.45">${gridLines}</g>`);
                        return;
                    }
                }
            }

            // 4. circle: (x, y) circle (r) 또는 circle [radius=r]
            if (stmt.includes('circle')) {
                const circleMatch = stmt.match(/(\([^\)]+\))\s*circle\s*(?:\(\s*([^)]+)\s*\)|\[\s*radius\s*=\s*([^\]]+)\s*\])/);
                if (circleMatch) {
                    const pt = parseCoord(circleMatch[1]);
                    const rStr = circleMatch[2] || circleMatch[3];
                    const r = parseUnit(rStr, scaleX);
                    if (pt) {
                        updateBounds(pt.x - r, pt.y - r);
                        updateBounds(pt.x + r, pt.y + r);
                        svgElements.push(`<circle cx="${pt.x}" cy="${pt.y}" r="${r}" stroke="${stroke}" stroke-width="${strokeWidth}" fill="${fill}" ${strokeDash} stroke-linecap="round" stroke-linejoin="round" />`);
                        return;
                    }
                }
            }

            // 5. ellipse: (x, y) ellipse (rx and ry)
            if (stmt.includes('ellipse')) {
                const ellipseMatch = stmt.match(/(\([^\)]+\))\s*ellipse\s*\(\s*([^)]+?)\s+and\s+([^)]+?)\s*\)/);
                if (ellipseMatch) {
                    const pt = parseCoord(ellipseMatch[1]);
                    const rx = parseUnit(ellipseMatch[2], scaleX);
                    const ry = parseUnit(ellipseMatch[3], scaleY);
                    if (pt) {
                        updateBounds(pt.x - rx, pt.y - ry);
                        updateBounds(pt.x + rx, pt.y + ry);
                        svgElements.push(`<ellipse cx="${pt.x}" cy="${pt.y}" rx="${rx}" ry="${ry}" stroke="${stroke}" stroke-width="${strokeWidth}" fill="${fill}" ${strokeDash} stroke-linecap="round" stroke-linejoin="round" />`);
                        return;
                    }
                }
            }

            // 6. rectangle: (x1, y1) rectangle (x2, y2)
            if (stmt.includes('rectangle')) {
                const rectMatch = stmt.match(/(\([^\)]+\))\s*rectangle\s*(\([^\)]+\))/);
                if (rectMatch) {
                    const p1 = parseCoord(rectMatch[1]);
                    const p2 = parseCoord(rectMatch[2]);
                    if (p1 && p2) {
                        const rx = Math.min(p1.x, p2.x);
                        const ry = Math.min(p1.y, p2.y);
                        const rw = Math.abs(p1.x - p2.x);
                        const rh = Math.abs(p1.y - p2.y);
                        updateBounds(rx, ry);
                        updateBounds(rx + rw, ry + rh);
                        svgElements.push(`<rect x="${rx}" y="${ry}" width="${rw}" height="${rh}" stroke="${stroke}" stroke-width="${strokeWidth}" fill="${fill}" ${strokeDash} stroke-linecap="round" stroke-linejoin="round" />`);
                        return;
                    }
                }
            }

            // 7. arc: (x, y) arc (start:end:radius)
            if (stmt.includes('arc')) {
                const arcMatch = stmt.match(/(\([^\)]+\))\s*arc\s*\(\s*(-?[\d.]+)\s*:\s*(-?[\d.]+)\s*:\s*([^)]+)\s*\)/);
                if (arcMatch) {
                    const startPt = parseCoord(arcMatch[1]);
                    const startAngle = parseFloat(arcMatch[2]);
                    const endAngle = parseFloat(arcMatch[3]);
                    const r = parseUnit(arcMatch[4], scaleX);
                    if (startPt) {
                        const startRad = (startAngle * Math.PI) / 180;
                        const endRad = (endAngle * Math.PI) / 180;
                        const centerX = startPt.x - r * Math.cos(startRad);
                        const centerY = startPt.y + r * Math.sin(startRad);
                        const endX = centerX + r * Math.cos(endRad);
                        const endY = centerY - r * Math.sin(endRad);

                        updateBounds(startPt.x, startPt.y);
                        updateBounds(endX, endY);
                        // 호(Arc)를 따라 실제 점들을 샘플링하여 정확한 바운딩 박스 계산 (원 전체 확장 방지)
                        const arcSteps = 8;
                        for (let s = 1; s < arcSteps; s++) {
                            const a = startAngle + (endAngle - startAngle) * (s / arcSteps);
                            const aRad = (a * Math.PI) / 180;
                            const ax = centerX + r * Math.cos(aRad);
                            const ay = centerY - r * Math.sin(aRad);
                            updateBounds(ax, ay);
                        }

                        const angleDiff = Math.abs(endAngle - startAngle);
                        const largeArc = angleDiff > 180 ? 1 : 0;
                        const sweep = endAngle > startAngle ? 0 : 1;

                        const arcPath = `M ${startPt.x} ${startPt.y} A ${r} ${r} 0 ${largeArc} ${sweep} ${endX} ${endY}`;
                        svgElements.push(`<path d="${arcPath}" stroke="${stroke}" stroke-width="${strokeWidth}" fill="${fill}" ${strokeDash} stroke-linecap="round" stroke-linejoin="round" ${markerStart} ${markerEnd} />`);
                        return;
                    }
                }
            }

            // 8. plot: plot[domain=min:max] (\x, {expr})
            if (stmt.includes('plot')) {
                const domainMatch = stmt.match(/domain\s*=\s*(-?[\d.]+)\s*:\s*(-?[\d.]+)/);
                const minDomain = domainMatch ? parseFloat(domainMatch[1]) : -2;
                const maxDomain = domainMatch ? parseFloat(domainMatch[2]) : 2;

                const exprMatch = stmt.match(/plot\s*(?:\[[^\]]*\])?\s*\(\s*\\?x\s*,\s*\{?([^}]+)\}?\s*\)/i);
                const rawExpr = exprMatch ? exprMatch[1].trim() : 'x^2';
                let compiledFn = null;
                try {
                    let jsExpr = rawExpr
                        .replace(/\\x/g, 'x')
                        .replace(/x\^3/g, 'Math.pow(x,3)')
                        .replace(/x\^2/g, 'Math.pow(x,2)')
                        .replace(/x\^([\d.]+)/g, 'Math.pow(x,$1)')
                        .replace(/sin\(x\)/g, 'Math.sin(x)')
                        .replace(/cos\(x\)/g, 'Math.cos(x)')
                        .replace(/tan\(x\)/g, 'Math.tan(x)')
                        .replace(/sqrt\(x\)/g, 'Math.sqrt(x)')
                        .replace(/exp\(x\)/g, 'Math.exp(x)')
                        .replace(/ln\(x\)/g, 'Math.log(x)');

                    jsExpr = jsExpr.replace(/(\d+)\s*x/g, '$1*x');
                    compiledFn = new Function('x', 'return ' + jsExpr);
                } catch (e) {
                    compiledFn = () => 0;
                }

                const samples = 100;
                const step = (maxDomain - minDomain) / samples;
                const plotPoints = [];

                for (let i = 0; i <= samples; i++) {
                    const xVal = minDomain + i * step;
                    let yVal = 0;
                    try {
                        yVal = compiledFn(xVal);
                    } catch (_) {
                        yVal = 0;
                    }
                    if (!isNaN(yVal) && isFinite(yVal)) {
                        const pt = parseCoord(`(${xVal}, ${yVal})`);
                        if (pt) plotPoints.push(pt);
                    }
                }

                if (plotPoints.length >= 2) {
                    const pointsStr = plotPoints.map(p => `${p.x.toFixed(2)},${p.y.toFixed(2)}`).join(' ');
                    svgElements.push(`<polyline points="${pointsStr}" stroke="${stroke}" stroke-width="${strokeWidth}" fill="none" ${strokeDash} stroke-linecap="round" stroke-linejoin="round" ${markerStart} ${markerEnd} />`);
                    return;
                }
            }

            // 9. Polyline & Polygon (-- 및 -- cycle)
            if (pathCoords.length >= 2) {
                let pts = pathCoords.map(p => ({ x: p.x, y: p.y }));
                if (pts.length >= 2 && (shortenStart > 0 || shortenEnd > 0)) {
                    if (shortenStart > 0) {
                        const dx = pts[1].x - pts[0].x;
                        const dy = pts[1].y - pts[0].y;
                        const d = Math.sqrt(dx * dx + dy * dy);
                        if (d > shortenStart) {
                            pts[0].x += (dx / d) * shortenStart;
                            pts[0].y += (dy / d) * shortenStart;
                        }
                    }
                    if (shortenEnd > 0) {
                        const last = pts.length - 1;
                        const dx = pts[last].x - pts[last - 1].x;
                        const dy = pts[last].y - pts[last - 1].y;
                        const d = Math.sqrt(dx * dx + dy * dy);
                        if (d > shortenEnd) {
                            pts[last].x -= (dx / d) * shortenEnd;
                            pts[last].y -= (dy / d) * shortenEnd;
                        }
                    }
                }

                const pointsStr = pts.map(p => `${p.x.toFixed(1)},${p.y.toFixed(1)}`).join(' ');
                if (stmt.includes('cycle')) {
                    svgElements.push(`<polygon points="${pointsStr}" stroke="${stroke}" stroke-width="${strokeWidth}" fill="${fill}" ${strokeDash} stroke-linecap="round" stroke-linejoin="round" />`);
                } else {
                    svgElements.push(`<polyline points="${pointsStr}" stroke="${stroke}" stroke-width="${strokeWidth}" fill="${fill}" ${strokeDash} stroke-linecap="round" stroke-linejoin="round" ${markerStart} ${markerEnd} />`);
                }
            }
        });

        if (minX === Infinity || !svgElements.length) {
            return '';
        }

        // 여백: 스트로크 및 화살표 마커가 잘리지 않는 최소 안전 여백(4px) 설정
        const padding = 4;
        const svgWidth = Math.ceil(maxX - minX + padding * 2);
        const svgHeight = Math.ceil(maxY - minY + padding * 2);
        const viewBox = `${(minX - padding).toFixed(1)} ${(minY - padding).toFixed(1)} ${svgWidth} ${svgHeight}`;

        const markerDefs = Array.from(usedColors).map(col => `
            <marker id="${svgId}-arrow-${col}" viewBox="0 -520 1000 520" refX="943" refY="-250" markerWidth="24" markerHeight="14" orient="auto">
                <g transform="scale(1,-1)">
                    <path d="M932 234C939 237 943 243 943 250C943 257 939 263 932 266C884 282 839 316 797 368C769 403 750 444 741 491C738 504 730 510 717 510C701 510 693 502 693 485L694 483L694 482C711 395 755 326 828 274L828 226C755 174 711 105 694 18L694 17L693 15C693-2 701-10 717-10C730-10 738-4 741 9C750 56 769 97 797 132C839 184 884 218 932 234Z" fill="${col === 'currentColor' ? 'black' : col}" />
                </g>
            </marker>
        `).join('\n');

        const widthEm = (svgWidth / EM).toFixed(3);
        const heightEm = (svgHeight / EM).toFixed(3);

        return `<svg xmlns="http://www.w3.org/2000/svg" width="${widthEm}em" height="${heightEm}em" viewBox="${viewBox}" style="display:block;margin:0;overflow:visible;"><defs>${markerDefs.trim()}</defs>${svgElements.join('')}</svg>`;
    }

    function renderTikzToHtml(tikz) {
        if (!tikz) return '';
        const cacheKey = tikz.trim();
        if (tikzRenderCache.has(cacheKey)) {
            return tikzRenderCache.get(cacheKey);
        }
        const svg = convertTikzToSvg(cacheKey);
        const result = svg ? svg.trim() : `<span class="graph-empty-placeholder">[그래프...]</span>`;
        if (tikzRenderCache.size >= MAX_TIKZ_CACHE) {
            const firstKey = tikzRenderCache.keys().next().value;
            tikzRenderCache.delete(firstKey);
        }
        tikzRenderCache.set(cacheKey, result);
        return result;
    }

    function parseBalancedBlock(str, startIdx, openChar = '{', closeChar = '}') {
        if (startIdx >= str.length || str[startIdx] !== openChar) return null;
        let depth = 1;
        let i = startIdx + 1;
        while (i < str.length && depth > 0) {
            if (str[i] === openChar) depth++;
            else if (str[i] === closeChar) depth--;
            i++;
        }
        if (depth === 0) {
            return {
                content: str.substring(startIdx + 1, i - 1),
                nextIndex: i
            };
        }
        return null;
    }

    function replaceTextCommand(html, cmdName, openTag, closeTag) {
        let searchStr = '\\' + cmdName + '{';
        let idx = 0;
        let safety = 0;

        while (safety < 1000) {
            safety++;
            idx = html.indexOf(searchStr, idx);
            if (idx === -1) break;

            let openBraceIdx = idx + searchStr.length - 1;
            let block = parseBalancedBlock(html, openBraceIdx, '{', '}');
            if (block) {
                let before = html.substring(0, idx);
                let innerContent = block.content;
                let after = html.substring(block.nextIndex);

                let transformedInner = replaceTextCommand(innerContent, cmdName, openTag, closeTag);
                let replacement = openTag + transformedInner + closeTag;

                html = before + replacement + after;
                idx = before.length + replacement.length;
            } else {
                idx += searchStr.length;
            }
        }
        return html;
    }

    function parseMathToHtml(rawText) {
        if (!rawText) return '<p><br></p>';

        // 1. 이미 정제된 Clean HTML 포맷인지 확인 (<p... 또는 <div class="bullet-item"...)
        const isCleanHtml = /<p\b|<div class="bullet-item"/i.test(rawText);

        let html = '';
        if (isCleanHtml) {
            html = rawText;
            // bullet-marker의 contenteditable="false" 속성 보장
            html = html.replace(/<span class="bullet-marker"([^>]*)>/gi, (m, attrs) => {
                if (/contenteditable/i.test(attrs)) return m;
                return `<span class="bullet-marker"${attrs} contenteditable="false">`;
            });
        } else {
            // 구버전 데이터(LaTeX 문법 및 raw text)를 Clean HTML로 안전하게 마이그레이션 변환
            html = parseLegacyLatexToCleanHtml(rawText);
        }

        // 2. TikZ 그래프 블록 (\begin{tikzpicture}...\end{tikzpicture}) 렌더링 및 임시 토큰 마스킹
        // (data-tikz 속성이나 SVG 내부의 $...$가 아래 수식 정규식에 의해 속성 따옴표가 파괴되는 현상 원천 차단!)
        const tikzBlocks = [];
        html = html.replace(/\\begin\{tikzpicture\}([\s\S]*?)\\end\{tikzpicture\}/gi, (match, body) => {
            const cleanTikz = unescapeHtmlEntities(body).trim();
            const rendered = renderTikzToHtml(cleanTikz);
            const graphHtml = `<span class="inline-graph" data-tikz="${escapeHtmlAttr(cleanTikz)}" contenteditable="false">${rendered.trim()}</span>`;
            const token = `___TIKZ_GRAPH_BLOCK_${tikzBlocks.length}___`;
            tikzBlocks.push(graphHtml);
            return token;
        });

        // 3. 수식 블록 ($$...$$, \[...\], $...$) 렌더링
        // 디스플레이 수식 ($$...$$ 또는 \[...\])
        html = html.replace(/(?<!\\)(?:\$\$([\s\S]*?)(?<!\\)\$\$|\\\[([\s\S]*?)\\\])/g, (match, m1, m2) => {
            const math = unescapeHtmlEntities(m1 !== undefined ? m1 : m2).trim();
            const rendered = renderLatexToHtml(math, false);
            return `<span class="inline-math" data-latex="${escapeHtmlAttr(math)}" contenteditable="false">${rendered}</span>`;
        });

        // 인라인 수식 ($...$)
        html = html.replace(/(?<!\\)\$(?!\$)([\s\S]*?)(?<!\\)\$/g, (match, math) => {
            const cleanMath = unescapeHtmlEntities(math).trim();
            const rendered = renderLatexToHtml(cleanMath, false);
            return `<span class="inline-math" data-latex="${escapeHtmlAttr(cleanMath)}" contenteditable="false">${rendered}</span>`;
        });

        // 4. 마스킹했던 TikZ 그래프 블록 안전하게 복원
        tikzBlocks.forEach((graphHtml, idx) => {
            html = html.split(`___TIKZ_GRAPH_BLOCK_${idx}___`).join(graphHtml);
        });

        return html || '<p><br></p>';
    }

    function parseLegacyLatexToCleanHtml(rawText) {
        if (!rawText) return '<p><br></p>';
        let text = rawText;

        // 1. 기존 데이터의 HTML 엔티티 정제
        text = text
            .replace(/&amp;lt;/g, '<')
            .replace(/&amp;gt;/g, '>')
            .replace(/&amp;amp;/g, '&')
            .replace(/&lt;/g, '<')
            .replace(/&gt;/g, '>')
            .replace(/&amp;/g, '&');

        // 기존 HTML 서식 태그를 표준 <b>, <i>, <u> 태그로 정규화
        text = text
            .replace(/<(?:strong|b)>(.*?)<\/(?:strong|b)>/gi, '<b>$1</b>')
            .replace(/<(?:em|i)>(.*?)<\/(?:em|i)>/gi, '<i>$1</i>')
            .replace(/<u>(.*?)<\/u>/gi, '<u>$1</u>');

        // 1.5. TikZ 블록 마스킹 (줄바꿈 <br> 치환 및 문단 분할 시 TikZ 코드가 라인별로 찢어지는 현상 방지)
        const legacyTikzBlocks = [];
        text = text.replace(/\\begin\{tikzpicture\}([\s\S]*?)\\end\{tikzpicture\}/gi, (match) => {
            const token = `___LEGACY_TIKZ_BLOCK_${legacyTikzBlocks.length}___`;
            legacyTikzBlocks.push(match);
            return token;
        });

        // 2. 수식 마스킹 (LaTeX 환경 파싱 중 특수문자 및 옵션 충돌 방지)
        const mathTokens = [];
        text = text.replace(/(?<!\\)\$\$([\s\S]*?)(?<!\\)\$\$/g, (match, math) => {
            const token = `___MATH_TOKEN_${mathTokens.length}___`;
            mathTokens.push(`$$${math.trim()}$$`);
            return token;
        });
        text = text.replace(/(?<!\\)\$(?!\$)([\s\S]*?)(?<!\\)\$/g, (match, math) => {
            const token = `___MATH_TOKEN_${mathTokens.length}___`;
            mathTokens.push(`$${math.trim()}$`);
            return token;
        });

        // 3. 줄바꿈 정제: \r\n -> <br>
        text = text.replace(/<br\s*\/?>\s*\r?\n/gi, '<br>');
        text = text.replace(/\r?\n\s*<br\s*\/?>/gi, '<br>');
        text = text.replace(/\r?\n/g, '<br>');
        text = text.replace(/(?:<br\s*\/?>){3,}/gi, '<br><br>');

        // 4. 서식 명령어 변환
        text = replaceTextCommand(text, 'textbf', '<b>', '</b>');
        text = replaceTextCommand(text, 'textit', '<i>', '</i>');
        text = replaceTextCommand(text, 'underline', '<u>', '</u>');

        // 5. \end{itemize} 바로 뒤에 붙은 인라인 텍스트 분리 (<br> 삽입하여 다음 문단으로 정상 파싱)
        text = text.replace(/\\end\{itemize\}([^\s<])/gi, '\\end{itemize}<br>$1');

        // 6. \begin{itemize} ... \end{itemize} 블록 변환
        const itemizeRegex = /\\begin\{itemize\}(?:\s*\[([^\]]*)\])?([\s\S]*?)\\end\{itemize\}/gi;
        let itemizePass = 0;
        while (itemizeRegex.test(text) && itemizePass < 10) {
            itemizePass++;
            text = text.replace(itemizeRegex, (_, optionsStr, body) => {
                return `___ITEMIZE_START___${parseItemizeBodyToCleanHtml(body, optionsStr)}___ITEMIZE_END___`;
            });
        }

        // 7. <br>로 분할하여 문단 블록 구성
        const BR_TOKEN = '___SAFE_BR_TOKEN___';
        text = text.replace(/<br\s*\/?>/gi, BR_TOKEN);

        // itemize 블록 경계의 불필요한 줄바꿈 토큰 흡수 (이중 빈 줄 원천 차단)
        text = text.replace(new RegExp(`${BR_TOKEN}___ITEMIZE_START___`, 'g'), '___ITEMIZE_START___');
        text = text.replace(new RegExp(`___ITEMIZE_END___${BR_TOKEN}`, 'g'), '___ITEMIZE_END___');

        const rawLines = text.split(BR_TOKEN);
        const blockHtmlList = [];

        rawLines.forEach(line => {
            let trimmed = line.trim();
            if (!trimmed) {
                blockHtmlList.push('<p><br></p>');
                return;
            }

            if (trimmed.includes('___ITEMIZE_START___')) {
                const parts = trimmed.split('___ITEMIZE_START___');
                if (parts[0].trim()) {
                    blockHtmlList.push(wrapInParagraph(parts[0].trim()));
                }
                const itemizeRest = parts[1].split('___ITEMIZE_END___');
                blockHtmlList.push(itemizeRest[0]);
                if (itemizeRest[1] && itemizeRest[1].trim()) {
                    blockHtmlList.push(wrapInParagraph(itemizeRest[1].trim()));
                }
                return;
            }

            blockHtmlList.push(wrapInParagraph(trimmed));
        });

        function wrapInParagraph(content) {
            let align = '';
            let padding = '';
            let margin = '';

            // 외곽 정렬 환경 검사 (\begin{center}, \begin{flushright})
            const centerMatch = content.match(/^\\begin\{center\}([\s\S]*?)\\end\{center\}$/i);
            const rightMatch = content.match(/^\\begin\{flushright\}([\s\S]*?)\\end\{flushright\}$/i);
            if (centerMatch) {
                align = 'center';
                content = centerMatch[1].trim();
            } else if (rightMatch) {
                align = 'right';
                content = rightMatch[1].trim();
            }

            // 들여쓰기 환경 검사 (\begin{leftskip}[len], \begin{tab}[len])
            const leftskipMatch = content.match(/^\\begin\{(?:leftskip|tab)\}(?:\s*\[([^\]]*)\])?([\s\S]*?)\\end\{(?:leftskip|tab)\}$/i);
            if (leftskipMatch) {
                let pad = (leftskipMatch[1] || '1em').trim();
                if (/^[0-9.]+$/.test(pad)) pad += 'em';
                padding = pad;
                content = leftskipMatch[2].trim();
            }

            // \vspace{...} 검사
            const vspaceMatch = content.match(/\\vspace\{([+-]?[0-9.]+(?:em|px)?)\}/i);
            if (vspaceMatch) {
                let m = vspaceMatch[1].trim();
                if (/^[+-]?[0-9.]+$/.test(m)) m += 'em';
                margin = m;
                content = content.replace(/\\vspace\{[+-]?[0-9.]+(?:em|px)?\}/i, '').trim();
            }

            // \\[...em] 줄바꿈 간격 검사
            const newlineSpacingMatch = content.match(/\\\\\[([+-]?[0-9.]+(?:em|px)?)\s*\]\s*$/i);
            if (newlineSpacingMatch) {
                if (!margin) {
                    let m = newlineSpacingMatch[1].trim();
                    if (/^[+-]?[0-9.]+$/.test(m)) m += 'em';
                    margin = m;
                }
                content = content.replace(/\\\\\[[+-]?[0-9.]+(?:em|px)?\s*\]\s*$/i, '').trim();
            }

            content = content.replace(/\\\\(?:\s*\[[^\]]*\])?/g, '<br>');

            const styles = [];
            if (align) styles.push(`text-align: ${align};`);
            if (padding) styles.push(`padding-left: ${padding};`);
            if (margin) styles.push(`margin-bottom: ${margin};`);
            const styleAttr = styles.length > 0 ? ` style="${styles.join(' ')}"` : '';

            return `<p${styleAttr}>${content || '<br>'}</p>`;
        }

        let resultHtml = blockHtmlList.length > 0 ? blockHtmlList.join('') : '<p><br></p>';

        // 마스킹했던 수식 복원
        mathTokens.forEach((m, idx) => {
            resultHtml = resultHtml.split(`___MATH_TOKEN_${idx}___`).join(m);
        });

        // 마스킹했던 TikZ 블록 복원
        legacyTikzBlocks.forEach((tikz, idx) => {
            resultHtml = resultHtml.split(`___LEGACY_TIKZ_BLOCK_${idx}___`).join(tikz);
        });

        return resultHtml;
    }

    function parseItemizeBodyToCleanHtml(body, optionsStr = '') {
        const itemRegex = /\\item(?![a-zA-Z])/g;
        const itemIndices = [];
        let match;
        while ((match = itemRegex.exec(body)) !== null) {
            itemIndices.push(match.index);
        }
        if (itemIndices.length === 0) {
            return body;
        }

        let defaultLeft = '';
        if (optionsStr) {
            const m = optionsStr.match(/left\s*=\s*([0-9.]+(?:em|px)?)/i);
            if (m) {
                defaultLeft = m[1];
                if (!defaultLeft.endsWith('em') && !defaultLeft.endsWith('px')) defaultLeft += 'em';
            }
        }

        let leadContent = body.substring(0, itemIndices[0]).trim();
        leadContent = leadContent.replace(/^(?:<br\s*\/?>)+|(?:<br\s*\/?>)+$/gi, '').trim();
        let result = leadContent ? `<p>${leadContent}</p>` : '';

        for (let k = 0; k < itemIndices.length; k++) {
            const startIdx = itemIndices[k];
            const nextStartIdx = (k + 1 < itemIndices.length) ? itemIndices[k + 1] : body.length;

            let cursor = startIdx + 5; // length of '\item'
            while (cursor < nextStartIdx && /\s/.test(body[cursor])) {
                cursor++;
            }

            let customLabel = '•';
            let itemLeft = null;
            let itemMargin = null;

            // 대괄호 옵션들 순차 검사 ([label], [left=...], [margin=...])
            while (cursor < nextStartIdx && body[cursor] === '[') {
                const closeBracket = body.indexOf(']', cursor);
                if (closeBracket === -1 || closeBracket >= nextStartIdx) break;
                const bracketContent = body.substring(cursor + 1, closeBracket).trim();
                const leftMatch = bracketContent.match(/^left\s*=\s*([0-9.]+(?:em|px)?)$/i);
                const marginMatch = bracketContent.match(/^margin(?:-bottom)?\s*=\s*([+-]?[0-9.]+(?:em|px)?)$/i);
                if (leftMatch) {
                    itemLeft = leftMatch[1];
                    if (!itemLeft.endsWith('em') && !itemLeft.endsWith('px')) itemLeft += 'em';
                } else if (marginMatch) {
                    itemMargin = marginMatch[1];
                    if (!itemMargin.endsWith('em') && !itemMargin.endsWith('px')) itemMargin += 'em';
                } else {
                    customLabel = bracketContent || '•';
                }
                cursor = closeBracket + 1;
                while (cursor < nextStartIdx && /\s/.test(body[cursor])) {
                    cursor++;
                }
            }

            let itemContent = body.substring(cursor, nextStartIdx).trim();
            itemContent = itemContent.replace(/^(?:<br\s*\/?>)+|(?:<br\s*\/?>)+$/gi, '').trim();

            // \vspace{...} 검사
            const itemVspaceMatch = itemContent.match(/\\vspace\{([+-]?[0-9.]+(?:em|px)?)\}/i);
            if (itemVspaceMatch) {
                if (!itemMargin) {
                    let m = itemVspaceMatch[1].trim();
                    if (/^[+-]?[0-9.]+$/.test(m)) m += 'em';
                    itemMargin = m;
                }
                itemContent = itemContent.replace(/\\vspace\{[+-]?[0-9.]+(?:em|px)?\}/i, '').trim();
            }

            itemContent = itemContent.replace(/\\\\(?:\s*\[[^\]]*\])?/g, '<br>');
            itemContent = itemContent.replace(/^(?:<br\s*\/?>)+|(?:<br\s*\/?>)+$/gi, '').trim();
            if (!itemContent) itemContent = '<br>';

            const finalLeft = itemLeft || defaultLeft;
            const itemStyles = [];
            if (finalLeft) itemStyles.push(`padding-left: ${finalLeft};`);
            if (itemMargin) itemStyles.push(`margin-bottom: ${itemMargin};`);
            const styleAttr = itemStyles.length > 0 ? ` style="${itemStyles.join(' ')}"` : '';

            if (!/<p\b/i.test(itemContent)) {
                itemContent = `<p>${itemContent}</p>`;
            }

            const itemBlock = `<div class="bullet-item"${styleAttr}><span class="bullet-marker" contenteditable="false">${escapeHtmlAttr(customLabel)}</span><div class="bullet-content">${itemContent}</div></div>`;
            result += itemBlock;
        }
        return result;
    }

    function serializeHtmlToText(textEl) {
        if (!textEl) return '';
        const clone = textEl.cloneNode(true);

        // 1. 인라인 수식 (.inline-math) -> 원본 LaTeX ($...$) 텍스트 노드로 치환
        clone.querySelectorAll('.inline-math').forEach(el => {
            const latex = (el.dataset.latex || '').trim();
            el.replaceWith(document.createTextNode(latex ? `$${latex}$` : ''));
        });

        // 2. 인라인 그래프 (.inline-graph) -> 원본 TikZ 텍스트 노드로 치환
        clone.querySelectorAll('.inline-graph').forEach(el => {
            const tikz = (el.dataset.tikz || '').trim();
            el.replaceWith(document.createTextNode(tikz ? `\\begin{tikzpicture}\n${tikz}\n\\end{tikzpicture}` : ''));
        });

        // 3. KaTeX 내부 렌더링 잔재 및 편집용 임시 보조 태그 제거
        clone.querySelectorAll('.trailing-soft-br').forEach(el => el.remove());
        clone.querySelectorAll('.katex, .katex-html').forEach(el => el.remove());

        // 4. DOM 구조와 스타일, 중첩 글머리 기호 전체를 100% 무손실로 반환 (\u200B 제거)
        return clone.innerHTML.replace(/\u200B/g, '').trim();
    }

    // =========================================================================
    // 3. 기하 및 영역 교차 판정 알고리즘 (Geometry & Intersection Utils)
    // =========================================================================
    function isNodeItemIntersecting(item, mLeft, mTop, mRight, mBottom) {
        const nLeft = item.left;
        const nTop = item.top;
        const nRight = nLeft + item.width;
        const nBottom = nTop + item.height;
        return !(nRight < mLeft || nLeft > mRight || nBottom < mTop || nTop > mBottom);
    }

    const ANCHOR_SIDES = [
        'top-left',
        'top-right',
        'bottom-left',
        'bottom-right'
    ];
    const LEGACY_EDGE_SIDE_MAP = {
        'top-left': 'top-left',
        'left-top': 'top-left',
        'top': 'top-left',
        'left': 'top-left',
        'top-right': 'top-right',
        'right-top': 'top-right',
        'right': 'top-right',
        'bottom-left': 'bottom-left',
        'left-bottom': 'bottom-left',
        'bottom': 'bottom-left',
        'bottom-right': 'bottom-right',
        'right-bottom': 'bottom-right'
    };
    const VALID_EDGE_SIDES = new Set(Object.keys(LEGACY_EDGE_SIDE_MAP));
    const EDGE_STUB_EM = 3;

    function normalizeEdgeSide(side) {
        if (!side) return null;
        return LEGACY_EDGE_SIDE_MAP[side] || null;
    }

    function getCornerAxes(side) {
        const canonical = normalizeEdgeSide(side);
        switch (canonical) {
            case 'top-left': return { hDir: 'left', hx: -1, vDir: 'top', vy: -1 };
            case 'top-right': return { hDir: 'right', hx: 1, vDir: 'top', vy: -1 };
            case 'bottom-left': return { hDir: 'left', hx: -1, vDir: 'bottom', vy: 1 };
            case 'bottom-right': return { hDir: 'right', hx: 1, vDir: 'bottom', vy: 1 };
            default: return null;
        }
    }

    function directionToNormal(dir) {
        switch (dir) {
            case 'top': return { dir: 'top', dx: 0, dy: -1 };
            case 'right': return { dir: 'right', dx: 1, dy: 0 };
            case 'bottom': return { dir: 'bottom', dx: 0, dy: 1 };
            case 'left': return { dir: 'left', dx: -1, dy: 0 };
            default: return { dir: null, dx: 0, dy: 0 };
        }
    }

    function resolveCornerDirections(p1, fromSide, p2, toSide) {
        const c1 = getCornerAxes(fromSide);
        const c2 = toSide ? getCornerAxes(toSide) : null;
        const dx = p2.x - p1.x;
        const dy = p2.y - p1.y;

        if (!c1) {
            return { d1: directionToNormal(null), d2: null };
        }

        if (!c2) {
            const scoreH = dx * c1.hx;
            const scoreV = dy * c1.vy;
            const dir1 = (scoreV > scoreH) ? c1.vDir : c1.hDir;
            return { d1: directionToNormal(dir1), d2: null };
        }

        let dir1, dir2;
        if (c1.hx === c2.hx && c1.vy === c2.vy) {
            if (Math.abs(dy) >= Math.abs(dx)) {
                dir1 = c1.hDir;
                dir2 = c2.hDir;
            } else {
                dir1 = c1.vDir;
                dir2 = c2.vDir;
            }
        } else if (c1.hx === -c2.hx && c1.vy === c2.vy) {
            if (dx * c1.hx > 0) {
                dir1 = c1.hDir;
                dir2 = c2.hDir;
            } else {
                dir1 = c1.vDir;
                dir2 = c2.vDir;
            }
        } else if (c1.hx === c2.hx && c1.vy === -c2.vy) {
            if (dy * c1.vy > 0) {
                dir1 = c1.vDir;
                dir2 = c2.vDir;
            } else {
                dir1 = c1.hDir;
                dir2 = c2.hDir;
            }
        } else {
            const facingH = (dx * c1.hx) > 0;
            const facingV = (dy * c1.vy) > 0;
            if (facingH && !facingV) {
                dir1 = c1.hDir;
                dir2 = c2.hDir;
            } else if (facingV && !facingH) {
                dir1 = c1.vDir;
                dir2 = c2.vDir;
            } else if (facingH && facingV) {
                if (Math.abs(dx) >= Math.abs(dy)) {
                    dir1 = c1.hDir;
                    dir2 = c2.hDir;
                } else {
                    dir1 = c1.vDir;
                    dir2 = c2.vDir;
                }
            } else {
                dir1 = c1.hDir;
                dir2 = c2.vDir;
            }
        }

        return { d1: directionToNormal(dir1), d2: directionToNormal(dir2) };
    }

    function simplifyOrthogonalPoints(rawPts) {
        const EPS = 1e-6;
        const pts = [];
        for (const pt of rawPts) {
            if (!pts.length || Math.hypot(pt.x - pts[pts.length - 1].x, pt.y - pts[pts.length - 1].y) > EPS) {
                pts.push({ x: pt.x, y: pt.y });
            }
        }
        let changed = true;
        while (changed && pts.length >= 3) {
            changed = false;
            for (let i = 1; i < pts.length - 1; i++) {
                const a = pts[i - 1], b = pts[i], c = pts[i + 1];
                const sameX = Math.abs(a.x - b.x) < EPS && Math.abs(b.x - c.x) < EPS;
                const sameY = Math.abs(a.y - b.y) < EPS && Math.abs(b.y - c.y) < EPS;
                if (sameX || sameY) {
                    pts.splice(i, 1);
                    changed = true;
                    break;
                }
            }
        }
        return pts;
    }

    function computeOrthogonalPath(p1, fromSide, p2, toSide = null) {
        const { d1, d2 } = resolveCornerDirections(p1, fromSide, p2, toSide);

        let stub1 = d1.dir ? EDGE_STUB_EM : 0;
        let stub2 = (d2 && d2.dir) ? EDGE_STUB_EM : 0;

        // 1. 같은 방향 변끼리 연결 (예: left ↔ left, right ↔ right, top ↔ top, bottom ↔ bottom)
        if (d1.dir && d2 && d1.dir === d2.dir) {
            const s1x = p1.x + d1.dx * stub1;
            const s1y = p1.y + d1.dy * stub1;
            const s2x = p2.x + d2.dx * stub2;
            const s2y = p2.y + d2.dy * stub2;
            if (d1.dir === 'left') {
                const laneX = Math.min(s1x, s2x);
                return simplifyOrthogonalPoints([p1, { x: laneX, y: p1.y }, { x: laneX, y: p2.y }, p2]);
            }
            if (d1.dir === 'right') {
                const laneX = Math.max(s1x, s2x);
                return simplifyOrthogonalPoints([p1, { x: laneX, y: p1.y }, { x: laneX, y: p2.y }, p2]);
            }
            if (d1.dir === 'top') {
                const laneY = Math.min(s1y, s2y);
                return simplifyOrthogonalPoints([p1, { x: p1.x, y: laneY }, { x: p2.x, y: laneY }, p2]);
            }
            if (d1.dir === 'bottom') {
                const laneY = Math.max(s1y, s2y);
                return simplifyOrthogonalPoints([p1, { x: p1.x, y: laneY }, { x: p2.x, y: laneY }, p2]);
            }
        }

        // 2. 마주보는 변 (left ↔ right, top ↔ bottom) 간격이 4em 미만이면 절반씩 돌출하여 겹침 방지
        if (d1.dir && d2 && d1.dx === -d2.dx && d1.dy === -d2.dy) {
            const gap = (p2.x - p1.x) * d1.dx + (p2.y - p1.y) * d1.dy;
            if (gap > 0 && gap < 2 * EDGE_STUB_EM) {
                stub1 = gap / 2;
                stub2 = gap / 2;
            }
        }

        const s1 = { x: p1.x + d1.dx * stub1, y: p1.y + d1.dy * stub1 };
        const s2 = d2 ? { x: p2.x + d2.dx * stub2, y: p2.y + d2.dy * stub2 } : { x: p2.x, y: p2.y };

        // 3. 기본: s1 -> s2 를 세로 먼저, 가로 나중 (s1.x, s2.y)으로 연결
        //    단, s1이 수직 방향(top/bottom)으로 나왔는데 s2가 정반대(노드 쪽)에 있으면 가로 먼저 이동해 되돌아감 방지
        let mid;
        if (d1.dy !== 0 && (s2.y - p1.y) * d1.dy <= 0 && Math.abs(s2.x - s1.x) > 1e-6) {
            mid = { x: s2.x, y: s1.y };
        } else {
            mid = { x: s1.x, y: s2.y };
        }

        const raw = d2 ? [p1, s1, mid, s2, p2] : [p1, s1, mid, p2];
        return simplifyOrthogonalPoints(raw);
    }

    function normalizeBendOffset(bend) {
        if (!bend || typeof bend !== 'object') return null;
        const dx = Number(bend.dx);
        const dy = Number(bend.dy);
        if (!Number.isFinite(dx) || !Number.isFinite(dy)) return null;
        return { dx, dy };
    }

    function computeDefaultBendPoints(p1, fromSide, p2, toSide) {
        const ortho = computeOrthogonalPath(p1, fromSide, p2, toSide);
        if (ortho.length === 4) {
            return { c1: { ...ortho[1] }, c2: { ...ortho[2] } };
        }
        if (ortho.length === 3) {
            return {
                c1: { ...ortho[1] },
                c2: {
                    x: Math.round((ortho[1].x + p2.x) / 2),
                    y: Math.round((ortho[1].y + p2.y) / 2)
                }
            };
        }
        if (ortho.length >= 5) {
            return { c1: { ...ortho[1] }, c2: { ...ortho[ortho.length - 2] } };
        }
        return {
            c1: {
                x: Math.round(p1.x + (p2.x - p1.x) / 3),
                y: Math.round(p1.y + (p2.y - p1.y) / 3)
            },
            c2: {
                x: Math.round(p1.x + (p2.x - p1.x) * 2 / 3),
                y: Math.round(p1.y + (p2.y - p1.y) * 2 / 3)
            }
        };
    }

    function isSegmentIntersectingRect(x1, y1, x2, y2, mLeft, mTop, mRight, mBottom) {
        // 1. AABB 빠른 탈락 검사
        const minX = Math.min(x1, x2);
        const maxX = Math.max(x1, x2);
        const minY = Math.min(y1, y2);
        const maxY = Math.max(y1, y2);

        if (maxX < mLeft || minX > mRight || maxY < mTop || minY > mBottom) {
            return false;
        }

        // 2. 끝점이 사각형 내부에 있는 경우
        if ((x1 >= mLeft && x1 <= mRight && y1 >= mTop && y1 <= mBottom) ||
            (x2 >= mLeft && x2 <= mRight && y2 >= mTop && y2 <= mBottom)) {
            return true;
        }

        // 3. Liang-Barsky 알고리즘
        const dx = x2 - x1;
        const dy = y2 - y1;
        const p = [-dx, dx, -dy, dy];
        const q = [x1 - mLeft, mRight - x1, y1 - mTop, mBottom - y1];
        let u1 = 0.0;
        let u2 = 1.0;

        for (let i = 0; i < 4; i++) {
            if (p[i] === 0) {
                if (q[i] < 0) return false;
            } else {
                const t = q[i] / p[i];
                if (p[i] < 0) {
                    if (t > u2) return false;
                    if (t > u1) u1 = t;
                } else {
                    if (t < u1) return false;
                    if (t < u2) u2 = t;
                }
            }
        }

        return u1 <= u2;
    }

    function isEdgeItemIntersecting(edgeItem, store, mLeft, mTop, mRight, mBottom) {
        if (!edgeItem || !store) return false;
        const pts = store.getEdgePathPoints(edgeItem);
        if (!pts || pts.length < 2) return false;

        for (let i = 0; i < pts.length - 1; i++) {
            if (isSegmentIntersectingRect(pts[i].x, pts[i].y, pts[i + 1].x, pts[i + 1].y, mLeft, mTop, mRight, mBottom)) {
                return true;
            }
        }
        return false;
    }

    // =========================================================================
    // 3. 뷰포트 & 그리드 관리자 (Viewport & Grid Manager)
    // =========================================================================
    class ViewportManager {
        constructor(gridEl, tooltipEl) {
            this.gridEl = gridEl;
            this.tooltipEl = tooltipEl;

            // 뷰포트 상태 변수
            this.panX = 0;
            this.panY = 0;
            this.scale = CONFIG.DEFAULT_SCALE;

            // 픽셀 및 크기 캐시
            this.cellSize = parseFloat(getComputedStyle(this.gridEl).fontSize) || CONFIG.DEFAULT_CELL_SIZE_PX;
            this.gridWidthEm = CONFIG.DEFAULT_GRID_SIZE_EM;
            this.gridHeightEm = CONFIG.DEFAULT_GRID_SIZE_EM;
            this.cachedViewWidth = window.innerWidth;
            this.cachedViewHeight = window.innerHeight;

            // 휠 클릭 패닝 인터랙션 상태
            this.isPanning = false;
            this.panStartX = 0;
            this.panStartY = 0;
            this.startPanX = 0;
            this.startPanY = 0;
            this.tooltipTimer = null;

            this.init();
        }

        init() {
            this.updatePixelDimensions();
            this.bindEvents();
            this.applyTransform();
        }

        updatePixelDimensions() {
            this.cachedViewWidth = window.innerWidth;
            this.cachedViewHeight = window.innerHeight;
            this.cellSize = parseFloat(getComputedStyle(this.gridEl).fontSize) || CONFIG.DEFAULT_CELL_SIZE_PX;
            this.gridPixelWidth = this.gridWidthEm * this.cellSize;
            this.gridPixelHeight = this.gridHeightEm * this.cellSize;
        }

        clampPan(x, y, s = this.scale) {
            const gridWidth = this.gridPixelWidth * s;
            const gridHeight = this.gridPixelHeight * s;
            const viewWidth = this.cachedViewWidth;
            const viewHeight = this.cachedViewHeight;

            let clampedX = x;
            let clampedY = y;

            if (gridWidth > viewWidth) {
                clampedX = Math.min(0, Math.max(viewWidth - gridWidth, x));
            } else {
                clampedX = 0;
            }

            if (gridHeight > viewHeight) {
                clampedY = Math.min(0, Math.max(viewHeight - gridHeight, y));
            } else {
                clampedY = 0;
            }

            return { x: clampedX, y: clampedY };
        }

        applyTransform() {
            this.gridEl.style.transform = `translate(${this.panX}px, ${this.panY}px) scale(${this.scale})`;
        }

        setPan(x, y) {
            const clamped = this.clampPan(x, y);
            this.panX = clamped.x;
            this.panY = clamped.y;
            this.applyTransform();
        }

        zoomAt(newScale, focusX, focusY) {
            const targetScale = Math.min(CONFIG.MAX_SCALE, Math.max(CONFIG.MIN_SCALE, newScale));
            if (targetScale === this.scale) return;

            const canvasX = (focusX - this.panX) / this.scale;
            const canvasY = (focusY - this.panY) / this.scale;

            const targetPanX = focusX - canvasX * targetScale;
            const targetPanY = focusY - canvasY * targetScale;

            this.scale = targetScale;
            const clamped = this.clampPan(targetPanX, targetPanY, targetScale);
            this.panX = clamped.x;
            this.panY = clamped.y;

            this.applyTransform();
            this.showTooltip(focusX + 14, focusY + 14, `${Math.round(this.scale * 200)}%`, CONFIG.TOOLTIP_HIDE_DELAY_MS);
        }

        showTooltip(x, y, text, autoHideDelay = 1000) {
            if (!this.tooltipEl) return;
            this.tooltipEl.textContent = text;

            const viewW = this.cachedViewWidth || window.innerWidth;
            const viewH = this.cachedViewHeight || window.innerHeight;
            const tooltipX = Math.min(viewW - 80, Math.max(10, x));
            const tooltipY = Math.min(viewH - 40, Math.max(10, y));

            this.tooltipEl.style.transform = `translate(${tooltipX}px, ${tooltipY}px)`;
            this.tooltipEl.classList.add('show');

            if (this.tooltipTimer) clearTimeout(this.tooltipTimer);
            if (autoHideDelay > 0) {
                this.tooltipTimer = setTimeout(() => {
                    this.tooltipEl.classList.remove('show');
                }, autoHideDelay);
            }
        }

        hideTooltip() {
            if (!this.tooltipEl) return;
            this.tooltipEl.classList.remove('show');
            if (this.tooltipTimer) clearTimeout(this.tooltipTimer);
        }

        screenToGrid(clientX, clientY) {
            const canvasX = (clientX - this.panX) / this.scale;
            const canvasY = (clientY - this.panY) / this.scale;
            return {
                x: Math.round(canvasX / this.cellSize),
                y: Math.round(canvasY / this.cellSize)
            };
        }

        screenToGridFloat(clientX, clientY) {
            const canvasX = (clientX - this.panX) / this.scale;
            const canvasY = (clientY - this.panY) / this.scale;
            return {
                x: canvasX / this.cellSize,
                y: canvasY / this.cellSize
            };
        }

        gridToScreen(gridX, gridY) {
            const canvasX = gridX * this.cellSize;
            const canvasY = gridY * this.cellSize;
            return {
                x: canvasX * this.scale + this.panX,
                y: canvasY * this.scale + this.panY
            };
        }

        ensureGridSize(maxColEm, maxRowEm) {
            const CHUNK_SIZE = 50;
            const targetWidth = Math.max(CONFIG.DEFAULT_GRID_SIZE_EM, Math.ceil((maxColEm + 2) / CHUNK_SIZE) * CHUNK_SIZE);
            const targetHeight = Math.max(CONFIG.DEFAULT_GRID_SIZE_EM, Math.ceil((maxRowEm + 2) / CHUNK_SIZE) * CHUNK_SIZE);

            if (targetWidth > this.gridWidthEm || targetHeight > this.gridHeightEm) {
                this.gridWidthEm = Math.max(this.gridWidthEm, targetWidth);
                this.gridHeightEm = Math.max(this.gridHeightEm, targetHeight);
                this.gridEl.style.width = `${this.gridWidthEm}em`;
                this.gridEl.style.height = `${this.gridHeightEm}em`;
                this.gridPixelWidth = this.gridWidthEm * this.cellSize;
                this.gridPixelHeight = this.gridHeightEm * this.cellSize;
            }
        }

        bindEvents() {
            // 브라우저 휠 버튼 클릭 시 윈도우 기본 자동 스크롤 모드 방지 (필수)
            window.addEventListener('mousedown', (e) => {
                if (e.button === 1) {
                    e.preventDefault();
                }
            });

            window.addEventListener('resize', () => {
                this.updatePixelDimensions();
                const clamped = this.clampPan(this.panX, this.panY);
                this.panX = clamped.x;
                this.panY = clamped.y;
                this.applyTransform();
            });

            // 마우스 휠: Ctrl + 휠 = 커서 중심 줌, Shift + 휠 = 가로 스크롤, 일반 휠 = 상하/좌우 스크롤
            window.addEventListener('wheel', (e) => {
                if (e.target && e.target.closest && e.target.closest('.modal-overlay')) {
                    return;
                }

                let dx = e.deltaX;
                let dy = e.deltaY;
                if (e.deltaMode === 1) {
                    dx *= 20;
                    dy *= 20;
                } else if (e.deltaMode === 2) {
                    dx *= (this.cachedViewWidth || window.innerWidth);
                    dy *= (this.cachedViewHeight || window.innerHeight);
                }

                if (e.ctrlKey || e.metaKey) {
                    e.preventDefault();
                    const isZoomIn = dy < 0;
                    const nextScale = getNextZoomStep(this.scale, isZoomIn);
                    this.zoomAt(nextScale, e.clientX, e.clientY);
                } else if (e.shiftKey) {
                    e.preventDefault();
                    if (dx === 0 && dy !== 0) {
                        this.setPan(this.panX - dy, this.panY);
                    } else {
                        this.setPan(this.panX - dx, this.panY - dy);
                    }
                } else {
                    e.preventDefault();
                    this.setPan(this.panX - dx, this.panY - dy);
                }
            }, { passive: false });

            // Ctrl 키 상태에 따른 커서 변경 (zoom-in)
            window.addEventListener('keydown', (e) => {
                if (e.key === 'Control') {
                    document.body.classList.add('is-ctrl-pressed');
                }
            });

            window.addEventListener('keyup', (e) => {
                if (e.key === 'Control') {
                    document.body.classList.remove('is-ctrl-pressed');
                    this.hideTooltip();
                }
            });

            window.addEventListener('blur', () => {
                document.body.classList.remove('is-ctrl-pressed');
                this.hideTooltip();
            });
        }
    }

    // =========================================================================
    // 4. 인메모리 데이터 스토어 & 요소 관리자 (Element Store & Manager)
    // =========================================================================
    class ElementStore {
        constructor(gridEl, viewport) {
            this.gridEl = gridEl;
            this.viewport = viewport;
            this.elementsMap = new Map();
            this.renderQueueTimeout = null;
            this.idleRenderCallbackId = null;
            this.textEditor = null;
        }

        generateId(prefix = 'n') {
            return prefix + Math.random().toString(36).substring(2, 8);
        }

        createNodePreview(left, top) {
            const nodeId = this.generateId('n');
            const nodeDiv = document.createElement('div');
            nodeDiv.className = 'node';
            nodeDiv.id = nodeId;
            nodeDiv.style.left = `${left}em`;
            nodeDiv.style.top = `${top}em`;
            nodeDiv.style.width = `1em`;
            nodeDiv.style.height = `1em`;
            nodeDiv.dataset.left = left;
            nodeDiv.dataset.top = top;
            nodeDiv.dataset.width = 1;
            nodeDiv.dataset.height = 1;

            const contentsDiv = document.createElement('div');
            contentsDiv.className = 'node-contents';

            const textDiv = document.createElement('div');
            textDiv.className = 'node-text';
            contentsDiv.appendChild(textDiv);
            nodeDiv.appendChild(contentsDiv);

            // 4방향 리사이즈 핸들
            ['top', 'bottom', 'left', 'right'].forEach(side => {
                const handle = document.createElement('div');
                handle.className = `node-resize node-resize-${side}`;
                handle.dataset.resizeSide = side;
                nodeDiv.appendChild(handle);
            });

            // 4모서리 edge 연결 핸들 (각 모서리에서 가로/세로 1em 안쪽)
            ANCHOR_SIDES.forEach(side => {
                const anchor = document.createElement('div');
                anchor.className = `node-anchor node-anchor-${side}`;
                anchor.dataset.side = side;
                nodeDiv.appendChild(anchor);
            });

            this.gridEl.appendChild(nodeDiv);
            return nodeDiv;
        }

        registerNodeElement(nodeDiv, left, top, width, height, text = '', lazy = false) {
            const item = {
                id: nodeDiv.id,
                type: 'node',
                left,
                top,
                width,
                height,
                text,
                element: nodeDiv,
                isRendered: !lazy
            };

            this.elementsMap.set(nodeDiv.id, item);
            this.viewport.ensureGridSize(left + width, top + height);
            if (!lazy) {
                this.renderSingleNode(item);
            }
            return item;
        }

        createNodeElement(id, left, top, width, height, text = '', lazy = false) {
            const nodeDiv = this.createNodePreview(left, top);
            if (id) nodeDiv.id = id;
            nodeDiv.style.width = `${width}em`;
            nodeDiv.style.height = `${height}em`;
            nodeDiv.dataset.width = width;
            nodeDiv.dataset.height = height;

            const textDiv = nodeDiv.querySelector('.node-text');
            if (textDiv) {
                textDiv.innerHTML = lazy ? '' : parseMathToHtml(text);
            }

            this.registerNodeElement(nodeDiv, left, top, width, height, text, lazy);
            return nodeDiv;
        }

        getNodeAnchorPoint(nodeItem, side) {
            if (!nodeItem) return null;
            const canonical = normalizeEdgeSide(side);
            if (!canonical) return null;
            const x = nodeItem.left;
            const y = nodeItem.top;
            const w = nodeItem.width;
            const h = nodeItem.height;
            const ox = Math.min(1, w / 2);
            const oy = Math.min(1, h / 2);
            switch (canonical) {
                case 'top-left': return { x: x + ox, y: y + oy };
                case 'top-right': return { x: x + w - ox, y: y + oy };
                case 'bottom-left': return { x: x + ox, y: y + h - oy };
                case 'bottom-right': return { x: x + w - ox, y: y + h - oy };
                default: return null;
            }
        }

        getEdgeEndpoints(edgeItem) {
            if (!edgeItem) return null;
            const fromItem = this.elementsMap.get(edgeItem.fromNode);
            const toItem = this.elementsMap.get(edgeItem.toNode);
            if (!fromItem || fromItem.type !== 'node' || !toItem || toItem.type !== 'node') {
                return null;
            }
            const p1 = this.getNodeAnchorPoint(fromItem, edgeItem.fromSide);
            const p2 = this.getNodeAnchorPoint(toItem, edgeItem.toSide);
            if (!p1 || !p2) return null;
            return { x1: p1.x, y1: p1.y, x2: p2.x, y2: p2.y };
        }

        getEdgeControlPoints(edgeItem) {
            const ep = this.getEdgeEndpoints(edgeItem);
            if (!ep) return null;
            const p1 = { x: ep.x1, y: ep.y1 };
            const p2 = { x: ep.x2, y: ep.y2 };
            let c1, c2;
            if (edgeItem.bend1 && edgeItem.bend2) {
                c1 = { x: p1.x + edgeItem.bend1.dx, y: p1.y + edgeItem.bend1.dy };
                c2 = { x: p2.x + edgeItem.bend2.dx, y: p2.y + edgeItem.bend2.dy };
            } else {
                const def = computeDefaultBendPoints(p1, edgeItem.fromSide, p2, edgeItem.toSide);
                c1 = edgeItem.bend1 ? { x: p1.x + edgeItem.bend1.dx, y: p1.y + edgeItem.bend1.dy } : def.c1;
                c2 = edgeItem.bend2 ? { x: p2.x + edgeItem.bend2.dx, y: p2.y + edgeItem.bend2.dy } : def.c2;
            }
            return { p1, c1, c2, p2 };
        }

        getEdgePathPoints(edgeItem) {
            const ctrl = this.getEdgeControlPoints(edgeItem);
            if (!ctrl) return null;
            return [ctrl.p1, ctrl.c1, ctrl.c2, ctrl.p2];
        }

        createEdgeSvgStructure(edgeDiv) {
            const svgNS = 'http://www.w3.org/2000/svg';
            const svg = document.createElementNS(svgNS, 'svg');
            svg.setAttribute('class', 'edge-svg');

            const outlinePath = document.createElementNS(svgNS, 'path');
            outlinePath.setAttribute('class', 'edge-select-outline');

            const mainPath = document.createElementNS(svgNS, 'path');
            mainPath.setAttribute('class', 'edge-path');

            svg.appendChild(outlinePath);
            svg.appendChild(mainPath);
            edgeDiv.appendChild(svg);
        }

        applyEdgePathGeometry(edgeDiv, pts) {
            if (!edgeDiv || !pts || pts.length < 2) return;
            const PAD = 1;
            let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
            for (const p of pts) {
                if (p.x < minX) minX = p.x;
                if (p.y < minY) minY = p.y;
                if (p.x > maxX) maxX = p.x;
                if (p.y > maxY) maxY = p.y;
            }
            minX -= PAD;
            minY -= PAD;
            maxX += PAD;
            maxY += PAD;

            const svgW = Math.max(0.1, maxX - minX);
            const svgH = Math.max(0.1, maxY - minY);

            edgeDiv.style.left = `${minX}em`;
            edgeDiv.style.top = `${minY}em`;
            edgeDiv.style.width = `${svgW}em`;
            edgeDiv.style.height = `${svgH}em`;
            edgeDiv.style.transform = '';

            const svg = edgeDiv.querySelector('.edge-svg');
            if (svg) {
                svg.setAttribute('viewBox', `0 0 ${svgW} ${svgH}`);
            }

            const d = pts.map((p, i) => `${i === 0 ? 'M' : 'L'} ${p.x - minX} ${p.y - minY}`).join(' ');
            const outlinePath = edgeDiv.querySelector('.edge-select-outline');
            const mainPath = edgeDiv.querySelector('.edge-path');
            if (outlinePath) outlinePath.setAttribute('d', d);
            if (mainPath) mainPath.setAttribute('d', d);

            const startHandle = edgeDiv.querySelector('.edge-point-start');
            const endHandle = edgeDiv.querySelector('.edge-point-end');
            if (startHandle) {
                startHandle.style.left = `${pts[0].x - minX}em`;
                startHandle.style.top = `${pts[0].y - minY}em`;
            }
            if (endHandle) {
                const last = pts[pts.length - 1];
                endHandle.style.left = `${last.x - minX}em`;
                endHandle.style.top = `${last.y - minY}em`;
            }

            const bend1Handle = edgeDiv.querySelector('.edge-bend-1');
            const bend2Handle = edgeDiv.querySelector('.edge-bend-2');
            if (bend1Handle && pts.length >= 4) {
                bend1Handle.style.left = `${pts[1].x - minX}em`;
                bend1Handle.style.top = `${pts[1].y - minY}em`;
            }
            if (bend2Handle && pts.length >= 4) {
                bend2Handle.style.left = `${pts[2].x - minX}em`;
                bend2Handle.style.top = `${pts[2].y - minY}em`;
            }
        }

        createEdgePreview(p1, fromSide) {
            const edgeDiv = document.createElement('div');
            edgeDiv.className = 'edge is-preview';
            this.createEdgeSvgStructure(edgeDiv);
            this.gridEl.appendChild(edgeDiv);

            const pts = computeOrthogonalPath(p1, fromSide, p1, null);
            this.applyEdgePathGeometry(edgeDiv, pts);
            return edgeDiv;
        }

        createEdgeElement(id, fromNode, fromSide, toNode, toSide, bend1 = null, bend2 = null) {
            const edgeId = id || this.generateId('e');
            const normFromSide = normalizeEdgeSide(fromSide);
            const normToSide = normalizeEdgeSide(toSide);
            const edgeDiv = document.createElement('div');
            edgeDiv.className = 'edge';
            edgeDiv.id = edgeId;

            this.createEdgeSvgStructure(edgeDiv);

            ['start', 'end'].forEach(point => {
                const handle = document.createElement('div');
                handle.className = `edge-point edge-point-${point}`;
                handle.dataset.point = point;
                edgeDiv.appendChild(handle);
            });

            [1, 2].forEach(idx => {
                const handle = document.createElement('div');
                handle.className = `edge-bend edge-bend-${idx}`;
                handle.dataset.bend = String(idx);
                edgeDiv.appendChild(handle);
            });

            const item = {
                id: edgeId,
                type: 'edge',
                fromNode,
                fromSide: normFromSide,
                toNode,
                toSide: normToSide,
                bend1: normalizeBendOffset(bend1),
                bend2: normalizeBendOffset(bend2),
                element: edgeDiv
            };

            this.elementsMap.set(edgeId, item);
            this.gridEl.appendChild(edgeDiv);
            this.updateEdgeVisual(item);
            return edgeDiv;
        }

        updateEdgeVisual(edgeItemOrEl) {
            const item = (edgeItemOrEl && edgeItemOrEl.element)
                ? edgeItemOrEl
                : (edgeItemOrEl ? this.elementsMap.get(edgeItemOrEl.id) : null);
            if (!item || item.type !== 'edge') return;
            const pts = this.getEdgePathPoints(item);
            if (!pts || pts.length < 2) return;
            this.applyEdgePathGeometry(item.element, pts);
        }

        updateEdgesForNode(nodeId) {
            this.elementsMap.forEach(item => {
                if (item.type === 'edge' && (item.fromNode === nodeId || item.toNode === nodeId)) {
                    this.updateEdgeVisual(item);
                }
            });
        }

        hasDuplicateEdge(fromNode, fromSide, toNode, toSide, excludeEdgeId = null) {
            for (const item of this.elementsMap.values()) {
                if (item.type !== 'edge' || item.id === excludeEdgeId) continue;
                const sameDir = (item.fromNode === fromNode && item.fromSide === fromSide && item.toNode === toNode && item.toSide === toSide);
                const revDir = (item.fromNode === toNode && item.fromSide === toSide && item.toNode === fromNode && item.toSide === fromSide);
                if (sameDir || revDir) return true;
            }
            return false;
        }

        renderSingleNode(item) {
            if (!item || item.type !== 'node') return;
            if (item.isRendered) return;
            const textEl = item.element?.querySelector('.node-text');
            if (!textEl) return;
            if (item.element.classList.contains('is-editing')) return;

            textEl.innerHTML = parseMathToHtml(item.text || '');
            item.isRendered = true;

            if (this.textEditor && typeof this.textEditor.initGraphInContainer === 'function') {
                this.textEditor.initGraphInContainer(textEl);
            }
        }

        renderVisibleNodes() {
            if (!this.viewport) return;

            // 현재 뷰포트 중심 좌표 (em 단위)
            const windowMidX = window.innerWidth / 2;
            const windowMidY = window.innerHeight / 2;
            const cellSize = this.viewport.cellSize || 32;
            const scale = this.viewport.scale || 1;
            const panX = this.viewport.panX || 0;
            const panY = this.viewport.panY || 0;

            const centerGridX = (windowMidX - panX) / (scale * cellSize);
            const centerGridY = (windowMidY - panY) / (scale * cellSize);

            // 중심 기준 200em x 200em 영역 (반경 100em)
            const rangeHalf = 100;
            const viewMinX = centerGridX - rangeHalf;
            const viewMaxX = centerGridX + rangeHalf;
            const viewMinY = centerGridY - rangeHalf;
            const viewMaxY = centerGridY + rangeHalf;

            const unrenderedOutside = [];

            this.elementsMap.forEach((item) => {
                if (item.type !== 'node') return;
                if (item.isRendered) return;

                const nodeRight = item.left + item.width;
                const nodeBottom = item.top + item.height;
                const isOverlap = (nodeRight >= viewMinX && item.left <= viewMaxX && nodeBottom >= viewMinY && item.top <= viewMaxY);

                if (isOverlap) {
                    this.renderSingleNode(item);
                } else {
                    unrenderedOutside.push(item);
                }
            });

            // 200em 영역 밖의 미렌더링 노드들은 브라우저 유휴 시간에 백그라운드 선렌더링
            this.scheduleIdleRendering(unrenderedOutside);
        }

        queueRenderVisibleNodes(delay = 100) {
            if (this.renderQueueTimeout) clearTimeout(this.renderQueueTimeout);
            this.renderQueueTimeout = setTimeout(() => {
                this.renderVisibleNodes();
            }, delay);
        }

        scheduleIdleRendering(items) {
            if (!items || items.length === 0) return;
            if (this.idleRenderCallbackId) {
                if ('cancelIdleCallback' in window) {
                    cancelIdleCallback(this.idleRenderCallbackId);
                } else {
                    clearTimeout(this.idleRenderCallbackId);
                }
            }

            const runIdle = (deadline) => {
                let idx = 0;
                while (idx < items.length && (deadline ? deadline.timeRemaining() > 2 : true)) {
                    const item = items[idx++];
                    if (item && !item.isRendered) {
                        this.renderSingleNode(item);
                    }
                }
                if (idx < items.length) {
                    const remaining = items.slice(idx);
                    this.scheduleIdleRendering(remaining);
                }
            };

            if ('requestIdleCallback' in window) {
                this.idleRenderCallbackId = requestIdleCallback(runIdle, { timeout: 2000 });
            } else {
                this.idleRenderCallbackId = setTimeout(() => runIdle(null), 300);
            }
        }

        removeElement(id) {
            const item = this.elementsMap.get(id);
            if (!item) return;

            if (item.type === 'node') {
                const connectedEdgeIds = [];
                this.elementsMap.forEach((other, otherId) => {
                    if (other.type === 'edge' && (other.fromNode === id || other.toNode === id)) {
                        connectedEdgeIds.push(otherId);
                    }
                });
                connectedEdgeIds.forEach(edgeId => this.removeElement(edgeId));
            }

            if (item.element && item.element.parentNode) {
                item.element.parentNode.removeChild(item.element);
            }
            this.elementsMap.delete(id);
        }
    }

    // =========================================================================
    // 5. 선택 관리자 (Selection Manager)
    // =========================================================================
    class SelectionManager {
        constructor() {
            this.selectedElements = new Set();
            this.deleteBtn = document.getElementById('delete-btn');
        }

        updateUI(prevElements = null) {
            if (prevElements) {
                prevElements.forEach(el => {
                    if (!this.selectedElements.has(el)) {
                        el.classList.remove('selected');
                    }
                });
            } else {
                document.querySelectorAll('.node.selected, .edge.selected').forEach(el => {
                    if (!this.selectedElements.has(el)) {
                        el.classList.remove('selected');
                    }
                });
            }

            this.selectedElements.forEach(el => {
                el.classList.add('selected');
            });

            document.body.classList.toggle('single-selected', this.selectedElements.size === 1);
            if (this.deleteBtn) {
                this.deleteBtn.disabled = this.selectedElements.size === 0;
            }
        }

        select(el, isMulti = false) {
            const prev = new Set(this.selectedElements);
            if (!el) {
                this.clear();
                return;
            }
            if (isMulti) {
                if (this.selectedElements.has(el)) {
                    this.selectedElements.delete(el);
                } else {
                    this.selectedElements.add(el);
                }
            } else {
                this.selectedElements.clear();
                this.selectedElements.add(el);
            }
            this.updateUI(prev);
        }

        setSelection(elementsSet) {
            const prev = new Set(this.selectedElements);
            this.selectedElements.clear();
            if (elementsSet) {
                elementsSet.forEach(el => this.selectedElements.add(el));
            }
            this.updateUI(prev);
        }

        clear() {
            const prev = new Set(this.selectedElements);
            this.selectedElements.clear();
            this.updateUI(prev);
        }

        deleteSelected(store, historyManager = this.historyManager) {
            if (this.selectedElements.size === 0) return;
            if (historyManager) {
                historyManager.pushUndoSnapshot(historyManager.captureSnapshot());
            }
            this.selectedElements.forEach(el => {
                store.removeElement(el.id);
            });
            this.clear();
        }
    }

    // =========================================================================
    // 6. 히스토리 관리자 (History Manager - Undo / Redo)
    // =========================================================================
    class HistoryManager {
        constructor(store, viewport, selectionManager, dataManager = null) {
            this.store = store;
            this.viewport = viewport;
            this.selectionManager = selectionManager;
            this.dataManager = dataManager;
            this.undoStack = [];
            this.redoStack = [];
            this.MAX_HISTORY = 50;
            this.snapshotBeforeAction = null;
        }

        captureSnapshot() {
            const nodes = [];
            const edges = [];
            this.store.elementsMap.forEach(item => {
                if (item.type === 'node') {
                    let textContent = '';
                    if (item.element && item.element.classList.contains('is-editing')) {
                        const textEl = item.element.querySelector('.node-text');
                        textContent = textEl ? serializeHtmlToText(textEl) : (item.text || '');
                    } else {
                        textContent = item.text || '';
                    }
                    nodes.push({
                        id: item.id,
                        type: 'text',
                        x: item.left,
                        y: item.top,
                        width: item.width,
                        height: item.height,
                        text: textContent
                    });
                } else if (item.type === 'edge') {
                    const edgeSnap = {
                        id: item.id,
                        fromNode: item.fromNode,
                        fromSide: item.fromSide,
                        toNode: item.toNode,
                        toSide: item.toSide
                    };
                    if (item.bend1) edgeSnap.bend1 = { dx: item.bend1.dx, dy: item.bend1.dy };
                    if (item.bend2) edgeSnap.bend2 = { dx: item.bend2.dx, dy: item.bend2.dy };
                    edges.push(edgeSnap);
                }
            });
            return JSON.stringify({ nodes, edges });
        }

        recordActionStart() {
            this.snapshotBeforeAction = this.captureSnapshot();
        }

        commitAction() {
            if (!this.snapshotBeforeAction) return;
            this.pushUndoSnapshot(this.snapshotBeforeAction);
            this.snapshotBeforeAction = null;
        }

        discardActionStart() {
            this.snapshotBeforeAction = null;
        }

        pushUndoSnapshot(snapshot) {
            if (!snapshot) return;
            const current = this.captureSnapshot();
            if (snapshot === current) return; // 변화가 없으면 기록 안 함

            this.undoStack.push(snapshot);
            if (this.undoStack.length > this.MAX_HISTORY) {
                this.undoStack.shift();
            }
            this.redoStack.length = 0; // 새 액션 시 redo 스택 초기화

            if (this.dataManager) {
                this.dataManager.queueAutoSave();
            }
        }

        restoreSnapshot(jsonStr) {
            if (!jsonStr) return;
            const parsed = JSON.parse(jsonStr);
            const nodes = Array.isArray(parsed) ? parsed.filter(it => it.type === 'node' || it.type === 'box') : (parsed.nodes || []);
            const edges = Array.isArray(parsed) ? [] : (parsed.edges || []);

            const targetNodeIds = new Set(nodes.map(n => n.id));
            const targetEdgeIds = new Set(edges.map(e => e.id));

            // 1. 스냅샷에 없는 edge 먼저 삭제, 이후 없는 node 삭제
            const currentIds = Array.from(this.store.elementsMap.keys());
            currentIds.forEach(id => {
                const data = this.store.elementsMap.get(id);
                if (data && data.type === 'edge' && !targetEdgeIds.has(id)) {
                    if (data.element) this.selectionManager.selectedElements.delete(data.element);
                    this.store.removeElement(id);
                }
            });
            Array.from(this.store.elementsMap.keys()).forEach(id => {
                const data = this.store.elementsMap.get(id);
                if (data && data.type === 'node' && !targetNodeIds.has(id)) {
                    if (data.element) this.selectionManager.selectedElements.delete(data.element);
                    this.store.removeElement(id);
                }
            });

            // 2. nodes 생성 및 갱신 (edges보다 먼저 복원하여 참조 무결성 보장)
            nodes.forEach(node => {
                const x = node.x ?? node.left ?? 0;
                const y = node.y ?? node.top ?? 0;
                const width = node.width ?? 1;
                const height = node.height ?? 1;
                const text = node.text ?? '';

                const existing = this.store.elementsMap.get(node.id);
                if (!existing) {
                    this.store.createNodeElement(node.id, x, y, width, height, text);
                } else {
                    existing.left = x;
                    existing.top = y;
                    existing.width = width;
                    existing.height = height;

                    const textChanged = (existing.text !== text);
                    existing.text = text;

                    const el = existing.element;
                    el.dataset.left = x;
                    el.dataset.top = y;
                    el.dataset.width = width;
                    el.dataset.height = height;
                    el.style.left = `${x}em`;
                    el.style.top = `${y}em`;
                    el.style.width = `${width}em`;
                    el.style.height = `${height}em`;

                    const textEl = el.querySelector('.node-text');
                    if (textEl && textChanged) {
                        textEl.innerHTML = parseMathToHtml(text);
                    }
                }
            });

            // 3. edges 생성 및 갱신
            edges.forEach(edge => {
                const fromSide = normalizeEdgeSide(edge.fromSide);
                const toSide = normalizeEdgeSide(edge.toSide);
                if (!fromSide || !toSide) return;
                const existing = this.store.elementsMap.get(edge.id);
                if (!existing) {
                    this.store.createEdgeElement(edge.id, edge.fromNode, fromSide, edge.toNode, toSide, edge.bend1 || null, edge.bend2 || null);
                } else {
                    existing.fromNode = edge.fromNode;
                    existing.fromSide = fromSide;
                    existing.toNode = edge.toNode;
                    existing.toSide = toSide;
                    existing.bend1 = normalizeBendOffset(edge.bend1);
                    existing.bend2 = normalizeBendOffset(edge.bend2);
                    this.store.updateEdgeVisual(existing);
                }
            });

            // 4. 선택 상태 정리
            this.selectionManager.selectedElements.forEach(el => {
                if (!el.isConnected) {
                    this.selectionManager.selectedElements.delete(el);
                }
            });
            this.selectionManager.updateUI();

            // 5. 그리드 크기 갱신
            let maxCol = 0;
            let maxRow = 0;
            this.store.elementsMap.forEach(item => {
                if (item.type === 'node') {
                    const right = item.left + item.width;
                    const bottom = item.top + item.height;
                    if (right > maxCol) maxCol = right;
                    if (bottom > maxRow) maxRow = bottom;
                }
            });
            this.viewport.ensureGridSize(maxCol, maxRow);
        }

        undo() {
            if (this.undoStack.length === 0) return;
            const current = this.captureSnapshot();
            const prev = this.undoStack.pop();
            this.redoStack.push(current);
            this.restoreSnapshot(prev);

            if (this.dataManager) {
                this.dataManager.queueAutoSave();
            }
        }

        redo() {
            if (this.redoStack.length === 0) return;
            const current = this.captureSnapshot();
            const next = this.redoStack.pop();
            this.undoStack.push(current);
            this.restoreSnapshot(next);

            if (this.dataManager) {
                this.dataManager.queueAutoSave();
            }
        }
    }

    // =========================================================================
    // 7. 텍스트 편집 관리자 (Text Editor Manager)
    // =========================================================================
    class TextEditorManager {
        constructor(store, selectionManager, historyManager = null) {
            this.store = store;
            this.selectionManager = selectionManager;
            this.historyManager = historyManager;
            this.activeNode = null;
            this.textEditingInitialSnapshot = null;

            this.mathBubbleEl = document.getElementById('math-mini-code-bubble');
            this.activeMathTarget = null;
            this.initMathBubbleEvents();

            this.graphBubbleEl = document.getElementById('graph-mini-code-bubble');
            this.activeGraphTarget = null;
            this.initGraphBubbleEvents();

            this.markerBubbleEl = document.getElementById('marker-mini-bubble');
            this.activeMarkerTarget = null;
            this.initMarkerBubbleEvents();
        }

        // 문단(<p>)에 실제 텍스트나 수식/그래프가 있으면 내부의 더미 <br>을 모두 즉시 제거
        cleanupDummyBrInParagraph(pEl) {
            if (!pEl || pEl.tagName !== 'P') return;
            const hasText = (pEl.textContent || '').replace(/\u200B/g, '').trim().length > 0;
            const hasInlineObj = !!pEl.querySelector?.('.inline-math, .inline-graph');
            if (hasText || hasInlineObj) {
                pEl.querySelectorAll('br').forEach(br => br.remove());
            } else {
                const brs = pEl.querySelectorAll('br');
                if (brs.length === 0) {
                    pEl.innerHTML = '<br>';
                } else if (brs.length > 1) {
                    for (let i = 1; i < brs.length; i++) brs[i].remove();
                }
            }
        }

        initMathBubbleEvents() {
            if (!this.mathBubbleEl) return;

            this.mathBubbleEl.addEventListener('pointerdown', (e) => {
                e.stopPropagation();
            });

            // 수식 입력 중 실시간 렌더링 (위치는 처음 열었을 때 고정)
            this.mathBubbleEl.addEventListener('input', () => {
                if (!this.activeMathTarget) return;
                const code = (this.mathBubbleEl.innerText || this.mathBubbleEl.textContent || '').replace(/\u200B/g, '');
                this.activeMathTarget.dataset.latex = code;
                this.renderMathTarget(this.activeMathTarget);
            });

            this.mathBubbleEl.addEventListener('keydown', (e) => {
                if (!this.activeMathTarget) return;

                if (e.key === 'Enter') {
                    if (e.shiftKey) return;
                    e.preventDefault();
                    e.stopPropagation();
                    this.deactivateMathBubble(true, 'next');
                    return;
                }

                if (e.key === 'Backspace') {
                    const code = (this.mathBubbleEl.textContent || '').replace(/\u200B/g, '').trim();
                    if (!code) {
                        e.preventDefault();
                        e.stopPropagation();
                        this.deactivateMathBubble(false, 'prev');
                        return;
                    }
                }

                if (e.key === 'ArrowRight' || e.key === 'ArrowDown') {
                    if (this.isCaretAtEnd(this.mathBubbleEl)) {
                        e.preventDefault();
                        e.stopPropagation();
                        this.deactivateMathBubble(true, 'next');
                        return;
                    }
                }

                if (e.key === 'ArrowLeft' || e.key === 'ArrowUp') {
                    if (this.isCaretAtStart(this.mathBubbleEl)) {
                        e.preventDefault();
                        e.stopPropagation();
                        this.deactivateMathBubble(true, 'prev');
                        return;
                    }
                }

                if (e.key === 'Escape') {
                    e.preventDefault();
                    e.stopPropagation();
                    this.deactivateMathBubble(true, 'next');
                    return;
                }
            });

            this.mathBubbleEl.addEventListener('paste', (e) => {
                e.preventDefault();
                const pasteText = (e.clipboardData || window.clipboardData)?.getData('text/plain') || '';
                if (pasteText) {
                    document.execCommand('insertText', false, pasteText);
                }
            });
        }

        activateMathBubble(mathTarget, cursorPosition = 'end') {
            if (!this.mathBubbleEl || !mathTarget) return;

            if (this.activeMathTarget && this.activeMathTarget !== mathTarget) {
                this.deactivateMathBubble(true, 'none');
            }
            if (this.activeGraphTarget) {
                this.deactivateGraphBubble(true, 'none');
            }
            if (this.activeMarkerTarget) {
                this.deactivateMarkerBubble(true);
            }

            this.activeMathTarget = mathTarget;

            document.querySelectorAll('.inline-math.is-active').forEach(b => b.classList.remove('is-active'));
            mathTarget.classList.add('is-active');

            this.mathBubbleEl.textContent = mathTarget.dataset.latex || '';
            this.positionMathBubble(mathTarget);
            this.mathBubbleEl.classList.add('show');

            this.focusBlock(this.mathBubbleEl, cursorPosition === 'start');
        }

        positionMathBubble(mathTarget) {
            if (!this.mathBubbleEl || !mathTarget) return;

            const rect = mathTarget.getBoundingClientRect();
            const bubbleWidth = 180;

            let left = rect.left + (rect.width / 2) - (bubbleWidth / 2);
            let top = rect.top - 42;

            this.mathBubbleEl.classList.remove('point-down');

            if (top < 10) {
                top = rect.bottom + 8;
                this.mathBubbleEl.classList.add('point-down');
            }

            if (left < 10) left = 10;
            if (left + bubbleWidth > window.innerWidth - 10) {
                left = window.innerWidth - bubbleWidth - 10;
            }

            this.mathBubbleEl.style.left = `${left}px`;
            this.mathBubbleEl.style.top = `${top}px`;
            this.mathBubbleEl.style.minWidth = `${bubbleWidth}px`;
        }

        deactivateMathBubble(save = true, moveCursorDirection = 'none') {
            if (!this.mathBubbleEl) return;

            const target = this.activeMathTarget;
            this.activeMathTarget = null;
            this.mathBubbleEl.classList.remove('show');

            if (target) {
                target.classList.remove('is-active');
                const rawCode = this.mathBubbleEl.innerText || this.mathBubbleEl.textContent || '';
                const code = rawCode.replace(/\u200B/g, '').trim();

                const parent = target.parentNode;

                if (save && code) {
                    target.dataset.latex = code;
                    this.renderMathTarget(target);
                    this.cleanupDummyBrInParagraph(parent);

                    if (moveCursorDirection === 'next') {
                        this.placeCaretAfterNode(target);
                    } else if (moveCursorDirection === 'prev') {
                        this.placeCaretBeforeNode(target);
                    }
                } else {
                    const dummySpan = document.createElement('span');
                    parent?.insertBefore(dummySpan, target);
                    target.remove();

                    if (moveCursorDirection === 'prev') {
                        this.placeCaretBeforeNode(dummySpan);
                    } else if (moveCursorDirection === 'next') {
                        this.placeCaretAfterNode(dummySpan);
                    }
                    dummySpan.remove();
                    this.cleanupDummyBrInParagraph(parent);
                    if (parent && parent.childNodes.length === 1 && parent.firstChild.tagName === 'BR') {
                        this.focusBlock(parent, true);
                    }
                }
            }
        }

        renderMathTarget(target) {
            if (!target) return;
            const latex = (target.dataset.latex || '').trim();
            if (!latex) {
                target.innerHTML = `<span style="color: var(--color-e); font-style: italic; font-size: 0.9em; background: color-mix(in srgb, var(--color-c) 50%, transparent); padding: 0 4px; border-radius: 2px;">[$...]</span>`;
                return;
            }

            if (typeof katex !== 'undefined') {
                try {
                    target.innerHTML = renderLatexToHtml(latex, false);
                } catch (err) {
                    target.textContent = `$${latex}$`;
                }
            } else {
                target.textContent = `$${latex}$`;
            }
        }

        createInlineMathElement(latex = '') {
            const span = document.createElement('span');
            span.className = 'inline-math';
            span.dataset.latex = latex || '';
            span.contentEditable = 'false';
            this.renderMathTarget(span);
            return span;
        }

        initMathInContainer(container) {
            if (!container) return;
            container.querySelectorAll('.inline-math').forEach(span => {
                span.contentEditable = 'false';
                if (!span.querySelector('.katex')) {
                    this.renderMathTarget(span);
                }
            });
        }

        initGraphBubbleEvents() {
            if (!this.graphBubbleEl) return;

            this.graphBubbleEl.addEventListener('pointerdown', (e) => {
                e.stopPropagation();
            });

            this.graphBubbleEl.addEventListener('input', () => {
                if (!this.activeGraphTarget) return;
                const code = (this.graphBubbleEl.innerText || this.graphBubbleEl.textContent || '').replace(/\u200B/g, '');
                this.activeGraphTarget.dataset.tikz = code;
                this.renderGraphTarget(this.activeGraphTarget);
            });

            this.graphBubbleEl.addEventListener('keydown', (e) => {
                if (!this.activeGraphTarget) return;

                if (e.key === 'Enter') {
                    if (e.shiftKey) return;
                    e.preventDefault();
                    e.stopPropagation();
                    this.deactivateGraphBubble(true, 'next');
                    return;
                }

                if (e.key === 'Backspace') {
                    const code = (this.graphBubbleEl.textContent || '').replace(/\u200B/g, '').trim();
                    if (!code) {
                        e.preventDefault();
                        e.stopPropagation();
                        this.deactivateGraphBubble(false, 'prev');
                        return;
                    }
                }

                if (e.key === 'ArrowRight' || e.key === 'ArrowDown') {
                    if (this.isCaretAtEnd(this.graphBubbleEl)) {
                        e.preventDefault();
                        e.stopPropagation();
                        this.deactivateGraphBubble(true, 'next');
                        return;
                    }
                }

                if (e.key === 'ArrowLeft' || e.key === 'ArrowUp') {
                    if (this.isCaretAtStart(this.graphBubbleEl)) {
                        e.preventDefault();
                        e.stopPropagation();
                        this.deactivateGraphBubble(true, 'prev');
                        return;
                    }
                }

                if (e.key === 'Escape') {
                    e.preventDefault();
                    e.stopPropagation();
                    this.deactivateGraphBubble(true, 'next');
                    return;
                }
            });

            this.graphBubbleEl.addEventListener('paste', (e) => {
                e.preventDefault();
                const pasteText = (e.clipboardData || window.clipboardData)?.getData('text/plain') || '';
                if (pasteText) {
                    document.execCommand('insertText', false, pasteText);
                }
            });
        }

        activateGraphBubble(graphTarget, cursorPosition = 'end') {
            if (!this.graphBubbleEl || !graphTarget) return;

            if (this.activeGraphTarget && this.activeGraphTarget !== graphTarget) {
                this.deactivateGraphBubble(true, 'none');
            }
            if (this.activeMathTarget) {
                this.deactivateMathBubble(true, 'none');
            }
            if (this.activeMarkerTarget) {
                this.deactivateMarkerBubble(true);
            }

            this.activeGraphTarget = graphTarget;

            document.querySelectorAll('.inline-graph.is-active').forEach(b => b.classList.remove('is-active'));
            graphTarget.classList.add('is-active');

            this.graphBubbleEl.textContent = graphTarget.dataset.tikz || '';
            this.positionGraphBubble(graphTarget);
            this.graphBubbleEl.classList.add('show');

            this.focusBlock(this.graphBubbleEl, cursorPosition === 'start');
        }

        positionGraphBubble(graphTarget) {
            if (!this.graphBubbleEl || !graphTarget) return;

            const rect = graphTarget.getBoundingClientRect();
            const bubbleWidth = 240;

            let left = rect.left + (rect.width / 2) - (bubbleWidth / 2);
            let top = rect.top - 46;

            this.graphBubbleEl.classList.remove('point-down');

            if (top < 10) {
                top = rect.bottom + 8;
                this.graphBubbleEl.classList.add('point-down');
            }

            if (left < 10) left = 10;
            if (left + bubbleWidth > window.innerWidth - 10) {
                left = window.innerWidth - bubbleWidth - 10;
            }

            this.graphBubbleEl.style.left = `${left}px`;
            this.graphBubbleEl.style.top = `${top}px`;
            this.graphBubbleEl.style.minWidth = `${bubbleWidth}px`;
        }

        deactivateGraphBubble(save = true, moveCursorDirection = 'none') {
            if (!this.graphBubbleEl) return;

            const target = this.activeGraphTarget;
            this.activeGraphTarget = null;
            this.graphBubbleEl.classList.remove('show');

            if (target) {
                target.classList.remove('is-active');
                const rawCode = this.graphBubbleEl.innerText || this.graphBubbleEl.textContent || '';
                const code = rawCode.replace(/\u200B/g, '').trim();

                const parent = target.parentNode;

                if (save && code) {
                    target.dataset.tikz = code;
                    this.renderGraphTarget(target);
                    this.cleanupDummyBrInParagraph(parent);

                    if (moveCursorDirection === 'next') {
                        this.placeCaretAfterNode(target);
                    } else if (moveCursorDirection === 'prev') {
                        this.placeCaretBeforeNode(target);
                    }
                } else {
                    const dummySpan = document.createElement('span');
                    parent?.insertBefore(dummySpan, target);
                    target.remove();

                    if (moveCursorDirection === 'prev') {
                        this.placeCaretBeforeNode(dummySpan);
                    } else if (moveCursorDirection === 'next') {
                        this.placeCaretAfterNode(dummySpan);
                    }
                    dummySpan.remove();
                    this.cleanupDummyBrInParagraph(parent);
                    if (parent && parent.childNodes.length === 1 && parent.firstChild.tagName === 'BR') {
                        this.focusBlock(parent, true);
                    }
                }
            }
        }

        renderGraphTarget(target) {
            if (!target) return;
            const tikz = (target.dataset.tikz || '').trim();
            if (!tikz) {
                target.innerHTML = `<span class="graph-empty-placeholder">[그래프...]</span>`;
                return;
            }

            try {
                const svgHtml = renderTikzToHtml(tikz);
                if (svgHtml) {
                    target.innerHTML = svgHtml.trim();
                } else {
                    target.innerHTML = `<span class="graph-empty-placeholder">[그래프...]</span>`;
                }
            } catch (err) {
                console.error('TikZ render error:', err);
                target.innerHTML = `<span style="color: #f85149; font-size: 0.85em; background: rgba(248,81,73,0.1); padding: 2px 4px; border-radius: 2px;">그래프 오류</span>`;
            }
        }

        createInlineGraphElement(tikz = '') {
            const span = document.createElement('span');
            span.className = 'inline-graph';
            span.dataset.tikz = tikz || '';
            span.contentEditable = 'false';
            this.renderGraphTarget(span);
            return span;
        }

        initGraphInContainer(container) {
            if (!container) return;
            container.querySelectorAll('.inline-graph').forEach(span => {
                span.contentEditable = 'false';
                if (!span.querySelector('svg')) {
                    this.renderGraphTarget(span);
                }
            });
        }

        insertNewGraphAtCaret() {
            if (!this.activeNode) return;
            const textEl = this.activeNode.querySelector('.node-text');
            if (!textEl) return;

            textEl.focus();
            this.normalizeBlocks(textEl);

            const sel = window.getSelection();
            let range = null;
            if (sel && sel.rangeCount > 0) {
                const r = sel.getRangeAt(0);
                if (textEl.contains(r.commonAncestorContainer)) {
                    range = r;
                }
            }

            if (!range && this.savedSelectionRange) {
                range = this.savedSelectionRange;
            }

            if (!range) {
                this.placeCaretAtEnd(textEl);
                const s = window.getSelection();
                if (s && s.rangeCount > 0) range = s.getRangeAt(0);
            }

            if (!range) return;

            if (range.startContainer === textEl) {
                const targetP = this.getDeepestParagraph(textEl.lastElementChild || textEl.firstElementChild, true);
                if (targetP) {
                    this.focusBlock(targetP, false);
                    range = window.getSelection().getRangeAt(0);
                }
            }

            range.deleteContents();

            const graphSpan = this.createInlineGraphElement('');
            range.insertNode(graphSpan);

            const parent = graphSpan.parentNode;
            this.cleanupDummyBrInParagraph(parent);

            if (!graphSpan.nextSibling || graphSpan.nextSibling.nodeType !== Node.TEXT_NODE) {
                parent.insertBefore(document.createTextNode('\u200B'), graphSpan.nextSibling);
            } else if (graphSpan.nextSibling.nodeValue === '') {
                graphSpan.nextSibling.nodeValue = '\u200B';
            }

            this.activateGraphBubble(graphSpan, 'end');
        }

        getNextSiblingInlineGraph() {
            return this.findAdjacentInlineElement('next', 'inline-graph');
        }

        getPrevSiblingInlineGraph() {
            return this.findAdjacentInlineElement('prev', 'inline-graph');
        }

        initMarkerBubbleEvents() {
            if (!this.markerBubbleEl) return;

            this.markerBubbleEl.addEventListener('pointerdown', (e) => {
                e.stopPropagation();
            });

            this.markerBubbleEl.addEventListener('input', () => {
                if (!this.activeMarkerTarget) return;
                this.positionMarkerBubble(this.activeMarkerTarget);
            });

            this.markerBubbleEl.addEventListener('keydown', (e) => {
                if (!this.activeMarkerTarget) return;

                if (e.key === 'Enter') {
                    e.preventDefault();
                    e.stopPropagation();
                    this.deactivateMarkerBubble(true);
                    return;
                }

                if (e.key === 'Escape') {
                    e.preventDefault();
                    e.stopPropagation();
                    this.deactivateMarkerBubble(false);
                    return;
                }
            });

            this.markerBubbleEl.addEventListener('paste', (e) => {
                e.preventDefault();
                const pasteText = (e.clipboardData || window.clipboardData)?.getData('text/plain') || '';
                if (pasteText) {
                    document.execCommand('insertText', false, pasteText.trim());
                }
            });
        }

        activateMarkerBubble(markerEl) {
            if (!this.markerBubbleEl || !markerEl) return;

            if (this.activeMarkerTarget && this.activeMarkerTarget !== markerEl) {
                this.deactivateMarkerBubble(true);
            }
            if (this.activeMathTarget) {
                this.deactivateMathBubble(true, 'none');
            }
            if (this.activeGraphTarget) {
                this.deactivateGraphBubble(true, 'none');
            }

            this.activeMarkerTarget = markerEl;

            document.querySelectorAll('.bullet-marker.is-active').forEach(b => b.classList.remove('is-active'));
            markerEl.classList.add('is-active');

            this.markerBubbleEl.textContent = markerEl.textContent || '•';
            this.positionMarkerBubble(markerEl);
            this.markerBubbleEl.classList.add('show');

            this.focusBlock(this.markerBubbleEl, false);
            try {
                const range = document.createRange();
                range.selectNodeContents(this.markerBubbleEl);
                const sel = window.getSelection();
                sel?.removeAllRanges();
                sel?.addRange(range);
            } catch (_) { }
        }

        positionMarkerBubble(markerEl) {
            if (!this.markerBubbleEl || !markerEl) return;

            const rect = markerEl.getBoundingClientRect();
            const textLen = (this.markerBubbleEl.textContent || '').length;
            const bubbleWidth = Math.max(70, Math.min(200, textLen * 11 + 36));

            let left = rect.left + (rect.width / 2) - (bubbleWidth / 2);
            let top = rect.top - 42;

            this.markerBubbleEl.classList.remove('point-down');

            if (top < 10) {
                top = rect.bottom + 8;
                this.markerBubbleEl.classList.add('point-down');
            }

            if (left < 10) left = 10;
            if (left + bubbleWidth > window.innerWidth - 10) {
                left = window.innerWidth - bubbleWidth - 10;
            }

            this.markerBubbleEl.style.left = `${left}px`;
            this.markerBubbleEl.style.top = `${top}px`;
            this.markerBubbleEl.style.minWidth = `${bubbleWidth}px`;
        }

        deactivateMarkerBubble(save = true) {
            if (!this.markerBubbleEl) return;

            const target = this.activeMarkerTarget;
            this.activeMarkerTarget = null;
            this.markerBubbleEl.classList.remove('show');

            if (target) {
                target.classList.remove('is-active');
                if (save) {
                    const rawVal = this.markerBubbleEl.textContent || '';
                    const val = rawVal.trim();
                    target.textContent = val || '•';
                }

                const bulletItem = target.closest('.bullet-item');
                const contentEl = bulletItem?.querySelector(':scope > .bullet-content');
                const firstP = contentEl?.querySelector(':scope > p') || contentEl;
                if (firstP) {
                    this.focusBlock(firstP, true);
                }
            }
        }

        createBulletItemElement(marker = '•', contentHtml = '<p><br></p>') {
            const item = document.createElement('div');
            item.className = 'bullet-item';

            const markerEl = document.createElement('span');
            markerEl.className = 'bullet-marker';
            markerEl.contentEditable = 'false';
            markerEl.textContent = marker || '•';

            const contentEl = document.createElement('div');
            contentEl.className = 'bullet-content';
            if (contentHtml !== null) {
                let html = contentHtml || '<p><br></p>';
                if (!/<p\b/i.test(html)) {
                    html = `<p>${html}</p>`;
                }
                contentEl.innerHTML = html;
            }

            item.appendChild(markerEl);
            item.appendChild(contentEl);

            return item;
        }

        initBulletsInContainer(container) {
            if (!container) return;
            container.querySelectorAll('.bullet-marker').forEach(markerEl => {
                markerEl.contentEditable = 'false';
            });
        }

        getCurrentBulletItem() {
            const sel = window.getSelection();
            if (!sel || !sel.rangeCount) return null;
            const range = sel.getRangeAt(0);
            let node = range.startContainer;
            if (node.nodeType === Node.TEXT_NODE) {
                node = node.parentNode;
            }
            const item = node?.closest?.('.bullet-item');
            if (item && this.activeNode && this.activeNode.contains(item)) {
                return item;
            }
            return null;
        }

        // [규칙 2 & 규칙 4]:
        // - 일반 <p>에서 글머리 추가 시 -> 해당 <p>(내용 포함)가 그대로 list(.bullet-item) 안으로 들어감
        // - list 안에서 글머리 추가 시 -> 그 안에서 새 하위 list(.bullet-item) 추가
        insertBulletItem() {
            if (!this.activeNode) return;
            const textEl = this.activeNode.querySelector('.node-text');
            if (!textEl) return;

            textEl.focus();
            this.normalizeBlocks(textEl);

            const sel = window.getSelection();
            let range = null;
            if (sel && sel.rangeCount > 0) {
                const r = sel.getRangeAt(0);
                if (textEl.contains(r.commonAncestorContainer)) {
                    range = r;
                }
            }
            if (!range && this.savedSelectionRange) {
                range = this.savedSelectionRange;
            }

            if (!range) {
                const newBullet = this.createBulletItemElement('•', '<p><br></p>');
                textEl.appendChild(newBullet);
                this.focusBlock(newBullet.querySelector(':scope > .bullet-content > p'), true);
                return;
            }

            let node = range.startContainer;
            if (node.nodeType === Node.TEXT_NODE) node = node.parentNode;
            const currentBullet = node?.closest?.('.bullet-item');

            // [규칙 4]: 이미 list(.bullet-item) 안에 있는 경우 -> 그 안에서 새 하위 list 추가
            if (currentBullet && textEl.contains(currentBullet)) {
                const contentEl = currentBullet.querySelector(':scope > .bullet-content');
                let currentP = node?.closest?.('p');
                if (currentP && currentP.parentNode !== contentEl) currentP = null;

                // 글머리 기호의 수준(depth)과 상관없이 항상 기본 item은 기본 bullet('•')으로 통일
                const newSubBullet = this.createBulletItemElement('•', '<p><br></p>');

                if (currentP) {
                    const isPEmpty = (!currentP.textContent || currentP.textContent.replace(/\u200B/g, '').trim() === '') &&
                        !currentP.querySelector('.inline-math, .inline-graph');
                    if (isPEmpty && contentEl.children.length > 1) {
                        // Shift+Enter로 만든 두 번째 이후 빈 <p>에서 글머리 추가 시 그 자리에 하위 리스트 생성
                        currentP.replaceWith(newSubBullet);
                    } else {
                        // 현재 문단 바로 아래(같은 .bullet-content 내부)에 하위 리스트 추가
                        currentP.after(newSubBullet);
                    }
                } else {
                    contentEl.appendChild(newSubBullet);
                }

                const targetFocus = newSubBullet.querySelector(':scope > .bullet-content > p') || newSubBullet.querySelector(':scope > .bullet-content');
                this.focusBlock(targetFocus, true);
                return;
            }

            // [규칙 2]: 일반 문단(<p>)에서 글머리 추가를 누르면 해당 <p> 자체가 list 안에 들어감
            let targetBlock = range.startContainer;
            while (targetBlock && targetBlock.parentNode !== textEl) {
                targetBlock = targetBlock.parentNode;
            }

            if (targetBlock && targetBlock.tagName === 'P') {
                const newBullet = this.createBulletItemElement('•', null);
                if (targetBlock.style.paddingLeft) {
                    newBullet.style.paddingLeft = targetBlock.style.paddingLeft;
                    targetBlock.style.paddingLeft = '';
                    if (!targetBlock.getAttribute('style') || targetBlock.style.cssText.trim() === '') {
                        targetBlock.removeAttribute('style');
                    }
                }
                const contentEl = newBullet.querySelector(':scope > .bullet-content');
                targetBlock.replaceWith(newBullet);
                contentEl.appendChild(targetBlock);
                this.cleanupDummyBrInParagraph(targetBlock);
                this.focusBlock(targetBlock, false);
            } else {
                const newBullet = this.createBulletItemElement('•', '<p><br></p>');
                if (targetBlock) {
                    targetBlock.after(newBullet);
                } else {
                    textEl.appendChild(newBullet);
                }
                this.focusBlock(newBullet.querySelector(':scope > .bullet-content > p'), true);
            }
        }

        // [규칙 3-A]: list 안에서 Shift+Enter를 누르면 list(.bullet-content) 안에서 새로운 <p> 생성
        handleBulletShiftEnter(currentBullet) {
            const contentEl = currentBullet.querySelector(':scope > .bullet-content');
            if (!contentEl) return;

            const sel = window.getSelection();
            if (!sel || !sel.rangeCount) return;
            const range = sel.getRangeAt(0);
            range.deleteContents();

            let node = range.startContainer;
            if (node.nodeType === Node.TEXT_NODE) node = node.parentNode;
            let currentP = node?.closest?.('p');

            if (!currentP || currentP.parentNode !== contentEl) {
                const p = document.createElement('p');
                while (contentEl.firstChild && !(contentEl.firstChild.classList && contentEl.firstChild.classList.contains('bullet-item'))) {
                    p.appendChild(contentEl.firstChild);
                }
                this.cleanupDummyBrInParagraph(p);
                contentEl.insertBefore(p, contentEl.firstChild);
                currentP = p;
            }

            const newP = document.createElement('p');
            if (currentP.style.textAlign) newP.style.textAlign = currentP.style.textAlign;

            if (currentP.contains(range.startContainer)) {
                const splitRange = range.cloneRange();
                splitRange.setEnd(currentP, currentP.childNodes.length);
                const extractedFrag = splitRange.extractContents();

                const hasText = (extractedFrag.textContent || '').replace(/\u200B/g, '').trim().length > 0;
                const hasMath = extractedFrag.querySelector && !!extractedFrag.querySelector('.inline-math, .inline-graph');

                if (hasText || hasMath) {
                    newP.appendChild(extractedFrag);
                }
            }

            this.cleanupDummyBrInParagraph(currentP);
            this.cleanupDummyBrInParagraph(newP);

            currentP.after(newP);
            this.focusBlock(newP, true);
        }

        // [규칙 3-B]: list 안에서 Enter를 누르면 다음 list(.bullet-item) 생성
        handleBulletEnter(currentBullet) {
            const contentEl = currentBullet.querySelector(':scope > .bullet-content');
            if (!contentEl) return;

            const sel = window.getSelection();
            if (!sel || !sel.rangeCount) return;
            const range = sel.getRangeAt(0);
            range.deleteContents();

            let node = range.startContainer;
            if (node.nodeType === Node.TEXT_NODE) node = node.parentNode;
            let currentP = node?.closest?.('p');

            if (!currentP || currentP.parentNode !== contentEl) {
                const p = document.createElement('p');
                while (contentEl.firstChild && !(contentEl.firstChild.classList && contentEl.firstChild.classList.contains('bullet-item'))) {
                    p.appendChild(contentEl.firstChild);
                }
                this.cleanupDummyBrInParagraph(p);
                contentEl.insertBefore(p, contentEl.firstChild);
                currentP = p;
            }

            const markerText = currentBullet.querySelector(':scope > .bullet-marker')?.textContent || '•';
            const newBullet = this.createBulletItemElement(markerText, null);
            if (currentBullet.style.paddingLeft) {
                newBullet.style.paddingLeft = currentBullet.style.paddingLeft;
            }
            const newContentEl = newBullet.querySelector(':scope > .bullet-content');

            const newP = document.createElement('p');
            if (currentP.style.textAlign) newP.style.textAlign = currentP.style.textAlign;

            if (currentP.contains(range.startContainer)) {
                const splitRange = range.cloneRange();
                splitRange.setEnd(currentP, currentP.childNodes.length);
                const extractedFrag = splitRange.extractContents();

                const hasText = (extractedFrag.textContent || '').replace(/\u200B/g, '').trim().length > 0;
                const hasMath = extractedFrag.querySelector && !!extractedFrag.querySelector('.inline-math, .inline-graph');

                if (hasText || hasMath) {
                    newP.appendChild(extractedFrag);
                }
            }

            this.cleanupDummyBrInParagraph(currentP);
            this.cleanupDummyBrInParagraph(newP);
            newContentEl.appendChild(newP);

            // 현재 <p> 뒤에 있던 다른 문단이나 하위 리스트가 있다면 새 list로 함께 이동
            let nextSibling = currentP.nextSibling;
            while (nextSibling) {
                const toMove = nextSibling;
                nextSibling = nextSibling.nextSibling;
                newContentEl.appendChild(toMove);
            }

            currentBullet.after(newBullet);
            this.focusBlock(newP, true);
        }

        // [규칙 5]: list의 맨 앞에서 Backspace를 하면 글머리 삭제하고 일반 <p>로 복귀
        removeBulletItem(currentBullet) {
            const contentEl = currentBullet.querySelector(':scope > .bullet-content');
            const textEl = this.activeNode?.querySelector('.node-text');
            if (!textEl || !contentEl) return;

            const childNodes = Array.from(contentEl.childNodes);

            if (childNodes.length > 0) {
                let insertRef = currentBullet;
                let firstFocus = null;
                childNodes.forEach(child => {
                    if (currentBullet.style.paddingLeft && child.nodeType === Node.ELEMENT_NODE && !child.style.paddingLeft) {
                        child.style.paddingLeft = currentBullet.style.paddingLeft;
                    }
                    insertRef.after(child);
                    insertRef = child;
                    if (!firstFocus && child.nodeType === Node.ELEMENT_NODE) {
                        firstFocus = child;
                    }
                });
                currentBullet.remove();
                if (firstFocus) {
                    const targetP = firstFocus.tagName === 'P' ? firstFocus : this.getDeepestParagraph(firstFocus, false);
                    this.focusBlock(targetP || firstFocus, true);
                }
            } else {
                const p = document.createElement('p');
                if (currentBullet.style.paddingLeft) {
                    p.style.paddingLeft = currentBullet.style.paddingLeft;
                }
                p.innerHTML = '<br>';
                currentBullet.replaceWith(p);
                this.focusBlock(p, true);
            }
        }

        applyFormat(formatType) {
            if (!this.activeNode) return;
            const textEl = this.activeNode.querySelector('.node-text');
            if (!textEl) return;

            textEl.focus();

            const sel = window.getSelection();
            if (this.savedSelectionRange && (!sel || sel.rangeCount === 0 || !textEl.contains(sel.anchorNode))) {
                sel.removeAllRanges();
                sel.addRange(this.savedSelectionRange);
            }

            try {
                document.execCommand('styleWithCSS', false, false);
            } catch (_) { }

            if (formatType === 'bold') {
                document.execCommand('bold', false, null);
            } else if (formatType === 'italic') {
                document.execCommand('italic', false, null);
            } else if (formatType === 'underline') {
                document.execCommand('underline', false, null);
            }

            const currentSel = window.getSelection();
            if (currentSel && currentSel.rangeCount > 0 && textEl.contains(currentSel.anchorNode)) {
                this.savedSelectionRange = currentSel.getRangeAt(0).cloneRange();
            }
        }

        applyAlignment(alignType) {
            if (!this.activeNode) return;
            const textEl = this.activeNode.querySelector('.node-text');
            if (!textEl) return;

            textEl.focus();

            const sel = window.getSelection();
            if (this.savedSelectionRange && (!sel || sel.rangeCount === 0 || !textEl.contains(sel.anchorNode))) {
                sel.removeAllRanges();
                sel.addRange(this.savedSelectionRange);
            }

            const currentSel = window.getSelection();
            if (!currentSel || currentSel.rangeCount === 0) return;
            const range = currentSel.getRangeAt(0);
            if (!textEl.contains(range.commonAncestorContainer)) return;

            const allBlocks = this.getAllParagraphBlocks(textEl);

            const targetBlocks = allBlocks.filter(block => {
                if (range.collapsed) {
                    return block === range.startContainer || block.contains(range.startContainer);
                } else {
                    return range.intersectsNode(block);
                }
            });

            if (targetBlocks.length === 0 && allBlocks.length > 0) {
                let cur = this.getCurrentBlock(textEl);
                if (cur) {
                    const deep = this.getDeepestParagraph(cur, true);
                    if (deep) targetBlocks.push(deep);
                    else targetBlocks.push(cur);
                } else {
                    targetBlocks.push(allBlocks[0]);
                }
            }

            targetBlocks.forEach(target => {
                if (!target) return;

                if (alignType === 'left') {
                    target.style.textAlign = '';
                    if (!target.getAttribute('style') || target.style.cssText.trim() === '') {
                        target.removeAttribute('style');
                    }
                } else {
                    target.style.textAlign = alignType;
                }
            });

            if (currentSel.rangeCount > 0) {
                this.savedSelectionRange = currentSel.getRangeAt(0).cloneRange();
            }
        }

        getBlockIndent(block) {
            if (!block || !block.style) return 0;
            const pad = block.style.paddingLeft || '';
            if (!pad) return 0;
            const match = pad.match(/^([\d.]+)\s*em$/i);
            if (match) {
                return parseFloat(match[1]) || 0;
            }
            const num = parseFloat(pad);
            if (isNaN(num)) return 0;
            if (pad.endsWith('px')) {
                return Math.round(num / 16);
            }
            return Math.round(num);
        }

        applyIndent(delta) {
            if (!this.activeNode) return;
            const textEl = this.activeNode.querySelector('.node-text');
            if (!textEl) return;

            textEl.focus();

            const sel = window.getSelection();
            if (this.savedSelectionRange && (!sel || sel.rangeCount === 0 || !textEl.contains(sel.anchorNode))) {
                sel.removeAllRanges();
                sel.addRange(this.savedSelectionRange);
            }

            const currentSel = window.getSelection();
            if (!currentSel || currentSel.rangeCount === 0) return;
            const range = currentSel.getRangeAt(0);
            if (!textEl.contains(range.commonAncestorContainer)) return;

            const allBlocks = Array.from(textEl.children).filter(el =>
                el.tagName === 'P' || el.classList.contains('bullet-item') || el.tagName === 'DIV'
            );

            const targetBlocks = allBlocks.filter(block => {
                if (range.collapsed) {
                    return block === range.startContainer || block.contains(range.startContainer);
                } else {
                    return range.intersectsNode(block);
                }
            });

            if (targetBlocks.length === 0 && allBlocks.length > 0) {
                const cur = this.getCurrentBlock(textEl);
                if (cur) targetBlocks.push(cur);
                else targetBlocks.push(allBlocks[0]);
            }

            targetBlocks.forEach(block => {
                let target = block;
                if (range.collapsed && block.classList && block.classList.contains('bullet-item')) {
                    let node = range.startContainer;
                    if (node.nodeType === Node.TEXT_NODE) node = node.parentNode;
                    const innerBullet = node?.closest?.('.bullet-item');
                    if (innerBullet && block.contains(innerBullet)) {
                        target = innerBullet;
                    }
                }

                const curPadding = this.getBlockIndent(target);
                const nextPadding = Math.max(0, Math.min(10, Math.round(curPadding + delta)));

                if (nextPadding > 0) {
                    target.style.paddingLeft = `${nextPadding}em`;
                } else {
                    target.style.paddingLeft = '';
                    if (!target.getAttribute('style') || target.style.cssText.trim() === '') {
                        target.removeAttribute('style');
                    }
                }
            });

            if (currentSel.rangeCount > 0) {
                this.savedSelectionRange = currentSel.getRangeAt(0).cloneRange();
            }
        }

        getBlockMarginBottom(block) {
            if (!block || !block.style) return 0;
            const mb = block.style.marginBottom || '';
            if (!mb) {
                const parentBullet = block.closest?.('.bullet-item');
                if (parentBullet && parentBullet.style?.marginBottom) {
                    const matchParent = parentBullet.style.marginBottom.match(/^([+-]?[\d.]+)\s*em$/i);
                    if (matchParent) return parseFloat(matchParent[1]) || 0;
                    return parseFloat(parentBullet.style.marginBottom) || 0;
                }
                return 0;
            }
            const match = mb.match(/^([+-]?[\d.]+)\s*em$/i);
            if (match) {
                return parseFloat(match[1]) || 0;
            }
            const num = parseFloat(mb);
            if (isNaN(num)) return 0;
            if (mb.endsWith('px')) {
                return Math.round((num / 16) * 100) / 100;
            }
            return num;
        }

        showMarginTooltip(targetEl, marginVal) {
            let tip = document.getElementById('margin-feedback-tooltip');
            if (!tip) {
                tip = document.createElement('div');
                tip.id = 'margin-feedback-tooltip';
                tip.className = 'margin-feedback-tooltip';
                document.body.appendChild(tip);
            }

            if (this._marginTipTimer) {
                clearTimeout(this._marginTipTimer);
                this._marginTipTimer = null;
            }

            let text = '';
            if (marginVal > 0) {
                text = `+${marginVal.toFixed(2)}em`;
            } else if (marginVal < 0) {
                text = `${marginVal.toFixed(2)}em`;
            } else {
                text = '0em';
            }
            tip.textContent = text;

            if (targetEl && targetEl.getBoundingClientRect) {
                const rect = targetEl.getBoundingClientRect();
                const tipWidth = 70;
                let left = rect.left + 8;
                let top = rect.bottom + 6;

                if (left + tipWidth > window.innerWidth - 10) {
                    left = window.innerWidth - tipWidth - 10;
                }
                if (left < 10) left = 10;

                if (top + 32 > window.innerHeight - 10) {
                    top = rect.top - 34;
                }

                tip.style.left = `${left}px`;
                tip.style.top = `${top}px`;
            }

            tip.classList.add('show');

            this._marginTipTimer = setTimeout(() => {
                tip.classList.remove('show');
            }, 500);
        }

        applyBottomMargin(delta) {
            if (!this.activeNode) return;
            const textEl = this.activeNode.querySelector('.node-text');
            if (!textEl) return;

            textEl.focus();

            const sel = window.getSelection();
            if (this.savedSelectionRange && (!sel || sel.rangeCount === 0 || !textEl.contains(sel.anchorNode))) {
                sel.removeAllRanges();
                sel.addRange(this.savedSelectionRange);
            }

            const currentSel = window.getSelection();
            if (!currentSel || currentSel.rangeCount === 0) return;
            const range = currentSel.getRangeAt(0);
            if (!textEl.contains(range.commonAncestorContainer)) return;

            const allBlocks = this.getAllParagraphBlocks(textEl);

            const targetBlocks = allBlocks.filter(block => {
                if (range.collapsed) {
                    return block === range.startContainer || block.contains(range.startContainer);
                } else {
                    return range.intersectsNode(block);
                }
            });

            if (targetBlocks.length === 0 && allBlocks.length > 0) {
                let cur = this.getCurrentBlock(textEl);
                if (cur) {
                    const deep = this.getDeepestParagraph(cur, true);
                    if (deep) targetBlocks.push(deep);
                    else targetBlocks.push(cur);
                } else {
                    targetBlocks.push(allBlocks[0]);
                }
            }

            let lastVal = 0;
            targetBlocks.forEach(block => {
                const curMargin = this.getBlockMarginBottom(block);
                const nextMargin = Math.max(-2, Math.min(2, Math.round((curMargin + delta) * 100) / 100));
                lastVal = nextMargin;

                if (nextMargin !== 0) {
                    block.style.marginBottom = `${nextMargin}em`;
                } else {
                    block.style.marginBottom = '';
                    if (!block.getAttribute('style') || block.style.cssText.trim() === '') {
                        block.removeAttribute('style');
                    }
                }

                const parentBullet = block.closest?.('.bullet-item');
                if (parentBullet && parentBullet.style?.marginBottom) {
                    parentBullet.style.marginBottom = '';
                    if (!parentBullet.getAttribute('style') || parentBullet.style.cssText.trim() === '') {
                        parentBullet.removeAttribute('style');
                    }
                }
            });

            if (targetBlocks.length > 0) {
                this.showMarginTooltip(targetBlocks[targetBlocks.length - 1], lastVal);
            }

            if (currentSel.rangeCount > 0) {
                this.savedSelectionRange = currentSel.getRangeAt(0).cloneRange();
            }
        }

        insertNewMathAtCaret() {
            if (!this.activeNode) return;
            const textEl = this.activeNode.querySelector('.node-text');
            if (!textEl) return;

            textEl.focus();
            this.normalizeBlocks(textEl);

            const sel = window.getSelection();
            let range = null;
            if (sel && sel.rangeCount > 0) {
                const r = sel.getRangeAt(0);
                if (textEl.contains(r.commonAncestorContainer)) {
                    range = r;
                }
            }

            if (!range && this.savedSelectionRange) {
                range = this.savedSelectionRange;
            }

            if (!range) {
                this.placeCaretAtEnd(textEl);
                const s = window.getSelection();
                if (s && s.rangeCount > 0) range = s.getRangeAt(0);
            }

            if (!range) return;

            if (range.startContainer === textEl) {
                const targetP = this.getDeepestParagraph(textEl.lastElementChild || textEl.firstElementChild, true);
                if (targetP) {
                    this.focusBlock(targetP, false);
                    range = window.getSelection().getRangeAt(0);
                }
            }

            const selectedText = range.toString().replace(/\u200B/g, '').trim();
            range.deleteContents();

            const mathSpan = this.createInlineMathElement(selectedText);
            range.insertNode(mathSpan);

            const parent = mathSpan.parentNode;
            this.cleanupDummyBrInParagraph(parent);

            if (!mathSpan.nextSibling || mathSpan.nextSibling.nodeType !== Node.TEXT_NODE) {
                parent.insertBefore(document.createTextNode('\u200B'), mathSpan.nextSibling);
            } else if (mathSpan.nextSibling.nodeValue === '') {
                mathSpan.nextSibling.nodeValue = '\u200B';
            }

            this.activateMathBubble(mathSpan, 'end');
        }

        findAdjacentInlineElement(direction, className) {
            const sel = window.getSelection();
            if (!sel || !sel.rangeCount) return null;
            const range = sel.getRangeAt(0);
            if (!range.collapsed) return null;

            let node = range.startContainer;
            let offset = range.startOffset;

            if (direction === 'next') {
                if (node.nodeType === Node.TEXT_NODE) {
                    const remainingText = node.nodeValue.substring(offset).replace(/\u200B/g, '');
                    if (remainingText.length > 0) return null;

                    let next = node.nextSibling;
                    while (next && next.nodeType === Node.TEXT_NODE && next.nodeValue.replace(/\u200B/g, '').length === 0) {
                        next = next.nextSibling;
                    }
                    if (next && next.nodeType === Node.ELEMENT_NODE && next.classList.contains(className)) {
                        return next;
                    }
                } else if (node.nodeType === Node.ELEMENT_NODE) {
                    let idx = offset;
                    while (idx < node.childNodes.length) {
                        const child = node.childNodes[idx];
                        if (child.nodeType === Node.TEXT_NODE && child.nodeValue.replace(/\u200B/g, '').length === 0) {
                            idx++;
                            continue;
                        }
                        if (child.nodeType === Node.ELEMENT_NODE && child.classList.contains(className)) {
                            return child;
                        }
                        break;
                    }
                }
            } else if (direction === 'prev') {
                if (node.nodeType === Node.TEXT_NODE) {
                    const precedingText = node.nodeValue.substring(0, offset).replace(/\u200B/g, '');
                    if (precedingText.length > 0) return null;

                    let prev = node.previousSibling;
                    while (prev && prev.nodeType === Node.TEXT_NODE && prev.nodeValue.replace(/\u200B/g, '').length === 0) {
                        prev = prev.previousSibling;
                    }
                    if (prev && prev.nodeType === Node.ELEMENT_NODE && prev.classList.contains(className)) {
                        return prev;
                    }
                } else if (node.nodeType === Node.ELEMENT_NODE) {
                    let idx = offset - 1;
                    while (idx >= 0) {
                        const child = node.childNodes[idx];
                        if (child.nodeType === Node.TEXT_NODE && child.nodeValue.replace(/\u200B/g, '').length === 0) {
                            idx--;
                            continue;
                        }
                        if (child.nodeType === Node.ELEMENT_NODE && child.classList.contains(className)) {
                            return child;
                        }
                        break;
                    }
                }
            }
            return null;
        }

        getNextSiblingInlineMath() {
            return this.findAdjacentInlineElement('next', 'inline-math');
        }

        getPrevSiblingInlineMath() {
            return this.findAdjacentInlineElement('prev', 'inline-math');
        }

        placeCaretAtNodeStart(node) {
            if (!node) return;
            const range = document.createRange();
            if (node.nodeType === Node.TEXT_NODE) {
                range.setStart(node, 0);
            } else {
                range.selectNodeContents(node);
            }
            range.collapse(true);
            const sel = window.getSelection();
            sel?.removeAllRanges();
            sel?.addRange(range);
        }

        placeCaretAtNodeEnd(node) {
            if (!node) return;
            const range = document.createRange();
            if (node.nodeType === Node.TEXT_NODE) {
                range.setStart(node, node.length);
            } else {
                range.selectNodeContents(node);
            }
            range.collapse(false);
            const sel = window.getSelection();
            sel?.removeAllRanges();
            sel?.addRange(range);
        }

        placeCaretAfterNode(node) {
            if (!node || !node.parentNode) return;
            const parent = node.parentNode;
            const textEl = this.activeNode?.querySelector('.node-text');
            if (textEl) textEl.focus();

            this.cleanupDummyBrInParagraph(parent);

            let targetNode = node.nextSibling;
            let offset = 0;

            if (!targetNode || targetNode.nodeType !== Node.TEXT_NODE) {
                targetNode = document.createTextNode('\u200B');
                parent.insertBefore(targetNode, node.nextSibling);
                offset = 1;
            } else {
                if (targetNode.nodeValue.length === 0) {
                    targetNode.nodeValue = '\u200B';
                    offset = 1;
                } else if (targetNode.nodeValue.startsWith('\u200B')) {
                    offset = 1;
                } else {
                    offset = 0;
                }
            }

            const range = document.createRange();
            range.setStart(targetNode, offset);
            range.collapse(true);
            const sel = window.getSelection();
            sel?.removeAllRanges();
            sel?.addRange(range);
        }

        placeCaretBeforeNode(node) {
            if (!node || !node.parentNode) return;
            const parent = node.parentNode;
            const textEl = this.activeNode?.querySelector('.node-text');
            if (textEl) textEl.focus();

            this.cleanupDummyBrInParagraph(parent);

            let targetNode = node.previousSibling;
            let offset = 0;

            if (!targetNode || targetNode.nodeType !== Node.TEXT_NODE) {
                targetNode = document.createTextNode('\u200B');
                parent.insertBefore(targetNode, node);
                offset = 1;
            } else {
                if (targetNode.nodeValue.length === 0) {
                    targetNode.nodeValue = '\u200B';
                    offset = 1;
                } else {
                    offset = targetNode.nodeValue.length;
                }
            }

            const range = document.createRange();
            range.setStart(targetNode, offset);
            range.collapse(true);
            const sel = window.getSelection();
            sel?.removeAllRanges();
            sel?.addRange(range);
        }

        focusBlock(blockEl, atStart = true) {
            if (!blockEl) return;
            blockEl.focus();

            const range = document.createRange();
            const sel = window.getSelection();

            if (atStart) {
                if (blockEl.childNodes.length === 0) {
                    range.setStart(blockEl, 0);
                } else {
                    const firstChild = blockEl.firstChild;
                    if (firstChild.nodeType === Node.TEXT_NODE) {
                        const idx = firstChild.nodeValue.startsWith('\u200B') ? 1 : 0;
                        range.setStart(firstChild, Math.min(idx, firstChild.length));
                    } else if (firstChild.tagName && firstChild.tagName.toLowerCase() === 'br') {
                        range.setStartBefore(firstChild);
                    } else {
                        range.setStart(blockEl, 0);
                    }
                }
                range.collapse(true);
            } else {
                if (blockEl.childNodes.length === 0) {
                    range.setStart(blockEl, 0);
                    range.collapse(true);
                } else {
                    const lastChild = blockEl.lastChild;
                    if (lastChild.nodeType === Node.TEXT_NODE) {
                        range.setStart(lastChild, lastChild.length);
                        range.collapse(true);
                    } else if (lastChild.nodeType === Node.ELEMENT_NODE &&
                        (lastChild.classList.contains('inline-math') || lastChild.classList.contains('inline-graph'))) {
                        this.placeCaretAfterNode(lastChild);
                        return;
                    } else if (lastChild.tagName && lastChild.tagName.toLowerCase() === 'br') {
                        range.setStartBefore(lastChild);
                        range.collapse(true);
                    } else {
                        range.selectNodeContents(blockEl);
                        range.collapse(false);
                    }
                }
            }

            sel?.removeAllRanges();
            sel?.addRange(range);
        }

        isCaretAtStart(element) {
            if (!element) return false;
            const sel = window.getSelection();
            if (!sel || !sel.rangeCount) return false;
            const range = sel.getRangeAt(0);
            if (!range.collapsed) return false;
            if (!element.contains(range.startContainer)) return false;

            const cleanTotal = (element.textContent || '').replace(/\u200B/g, '').trim();
            const isEmptyOrOnlyBr = cleanTotal === '' && !element.querySelector('.inline-math, .inline-graph, img');
            if (isEmptyOrOnlyBr) return true;

            const testRange = document.createRange();
            testRange.setStart(element, 0);
            testRange.setEnd(range.startContainer, range.startOffset);
            const frag = testRange.cloneContents();
            const text = (frag.textContent || '').replace(/[\r\n\u200B]/g, '');
            if (text.length > 0) return false;
            if (frag.querySelector && (frag.querySelector('.inline-math, .inline-graph') || frag.querySelector('img') || frag.querySelector('br'))) return false;
            return true;
        }

        isCaretAtEnd(element) {
            if (!element) return false;
            const sel = window.getSelection();
            if (!sel || !sel.rangeCount) return false;
            const range = sel.getRangeAt(0);
            if (!range.collapsed) return false;
            if (!element.contains(range.endContainer)) return false;

            const cleanTotal = (element.textContent || '').replace(/\u200B/g, '').trim();
            const isEmptyOrOnlyBr = cleanTotal === '' && !element.querySelector('.inline-math, .inline-graph, img');
            if (isEmptyOrOnlyBr) return true;

            const testRange = document.createRange();
            testRange.setStart(range.endContainer, range.endOffset);
            testRange.setEnd(element, element.childNodes.length);
            const frag = testRange.cloneContents();
            const text = (frag.textContent || '').replace(/[\r\n\u200B]/g, '');
            if (text.length > 0) return false;
            if (frag.querySelector && (frag.querySelector('.inline-math, .inline-graph') || frag.querySelector('img'))) return false;

            const brs = frag.querySelectorAll ? Array.from(frag.querySelectorAll('br')) : [];
            if (brs.length > 1) return false;
            if (brs.length === 1 && element.lastChild?.nodeName !== 'BR') return false;

            return true;
        }

        getDeepestParagraph(block, atEnd = true) {
            if (!block) return null;
            if (block.classList && block.classList.contains('bullet-item')) {
                const contentEl = block.querySelector(':scope > .bullet-content');
                if (!contentEl) return block;

                if (!contentEl.querySelector(':scope > p')) {
                    const newP = document.createElement('p');
                    while (contentEl.firstChild && !(contentEl.firstChild.classList && contentEl.firstChild.classList.contains('bullet-item'))) {
                        newP.appendChild(contentEl.firstChild);
                    }
                    this.cleanupDummyBrInParagraph(newP);
                    contentEl.insertBefore(newP, contentEl.firstChild);
                }

                if (atEnd) {
                    let candidate = contentEl.lastElementChild;
                    while (candidate && candidate.classList && candidate.classList.contains('bullet-item')) {
                        const subContent = candidate.querySelector(':scope > .bullet-content');
                        if (subContent && subContent.lastElementChild) {
                            candidate = subContent.lastElementChild;
                        } else {
                            break;
                        }
                    }
                    if (candidate && candidate.tagName === 'P') return candidate;
                    const allP = contentEl.querySelectorAll('p');
                    if (allP.length > 0) return allP[allP.length - 1];
                    return contentEl;
                } else {
                    let candidate = contentEl.firstElementChild;
                    while (candidate && candidate.classList && candidate.classList.contains('bullet-item')) {
                        const subContent = candidate.querySelector(':scope > .bullet-content');
                        if (subContent && subContent.firstElementChild) {
                            candidate = subContent.firstElementChild;
                        } else {
                            break;
                        }
                    }
                    if (candidate && candidate.tagName === 'P') return candidate;
                    const firstP = contentEl.querySelector('p');
                    if (firstP) return firstP;
                    return contentEl;
                }
            }
            return block;
        }

        getAllParagraphBlocks(textEl) {
            const blocks = [];
            Array.from(textEl.children).forEach(child => {
                if (child.classList && child.classList.contains('bullet-item')) {
                    const ps = Array.from(child.querySelectorAll('p'));
                    if (ps.length > 0) {
                        ps.forEach(p => blocks.push(p));
                    } else {
                        blocks.push(child);
                    }
                } else if (child.tagName === 'P' || child.tagName === 'DIV') {
                    blocks.push(child);
                }
            });
            return blocks;
        }

        getCurrentBlock(textEl) {
            const sel = window.getSelection();
            if (!sel || !sel.rangeCount) return null;
            let node = sel.getRangeAt(0).startContainer;
            while (node && node.parentNode !== textEl) {
                node = node.parentNode;
            }
            return (node && node.parentNode === textEl) ? node : null;
        }

        normalizeBlocks(textEl) {
            if (!textEl) return;
            if (!textEl.childNodes.length) {
                textEl.innerHTML = '<p><br></p>';
                return;
            }

            let needsWrap = false;
            for (let node of textEl.childNodes) {
                if (node.nodeType === Node.TEXT_NODE) {
                    if (node.nodeValue.replace(/\u200B/g, '').trim().length > 0) {
                        needsWrap = true;
                        break;
                    }
                } else if (node.nodeType === Node.ELEMENT_NODE) {
                    const tag = node.tagName.toLowerCase();
                    if (tag !== 'p' && !node.classList.contains('bullet-item')) {
                        needsWrap = true;
                        break;
                    }
                }
            }

            if (needsWrap) {
                const newChildren = [];
                let currentInlineNodes = [];

                const flushInline = () => {
                    if (currentInlineNodes.length > 0) {
                        const p = document.createElement('p');
                        currentInlineNodes.forEach(n => p.appendChild(n));
                        this.cleanupDummyBrInParagraph(p);
                        newChildren.push(p);
                        currentInlineNodes = [];
                    }
                };

                Array.from(textEl.childNodes).forEach(node => {
                    if (node.nodeType === Node.ELEMENT_NODE && (node.tagName.toLowerCase() === 'p' || node.classList.contains('bullet-item'))) {
                        flushInline();
                        newChildren.push(node);
                    } else if (node.nodeType === Node.ELEMENT_NODE && node.tagName.toLowerCase() === 'br') {
                        flushInline();
                    } else {
                        currentInlineNodes.push(node);
                    }
                });
                flushInline();

                textEl.innerHTML = '';
                newChildren.forEach(child => textEl.appendChild(child));
            }

            textEl.querySelectorAll('.bullet-content').forEach(bc => {
                if (!bc.children.length) {
                    bc.innerHTML = '<p><br></p>';
                }
            });
            textEl.querySelectorAll('p').forEach(p => this.cleanupDummyBrInParagraph(p));

            if (!textEl.children.length) {
                textEl.innerHTML = '<p><br></p>';
            }
        }

        placeCaretAtEnd(el) {
            el.focus();
            this.normalizeBlocks(el);
            const lastChild = el.lastElementChild;
            if (!lastChild) {
                this.placeCaretAtNodeEnd(el);
                return;
            }
            const target = this.getDeepestParagraph(lastChild, true);
            this.focusBlock(target, false);
        }

        placeCaretAtPoint(textEl, x, y) {
            textEl.focus();
            let range = null;
            if (document.caretPositionFromPoint) {
                const pos = document.caretPositionFromPoint(x, y);
                if (pos && pos.offsetNode && textEl.contains(pos.offsetNode)) {
                    range = document.createRange();
                    range.setStart(pos.offsetNode, pos.offset);
                    range.collapse(true);
                }
            } else if (document.caretRangeFromPoint) {
                const r = document.caretRangeFromPoint(x, y);
                if (r && textEl.contains(r.startContainer)) {
                    range = r;
                }
            }

            const sel = window.getSelection();
            sel?.removeAllRanges();
            if (range) {
                if (range.startContainer === textEl) {
                    const block = textEl.children[range.startOffset] || textEl.lastElementChild;
                    if (block) {
                        const target = this.getDeepestParagraph(block, false);
                        this.focusBlock(target, false);
                        return;
                    }
                }
                sel?.addRange(range);
            } else {
                this.placeCaretAtEnd(textEl);
            }
        }

        // [규칙 1 & 규칙 3]:
        // - list 안에서는 Shift+Enter 시 list 내부에 새 <p> 생성
        // - 일반 문단에서는 Shift+Enter 시에도 새 <p> 생성
        insertSoftLineBreakAtCaret(textEl) {
            const currentBullet = this.getCurrentBulletItem();
            if (currentBullet) {
                this.handleBulletShiftEnter(currentBullet);
            } else {
                this.insertParagraphBreakAtCaret(textEl);
            }
        }

        // [규칙 1]: 일반 문단에서 Enter / Shift+Enter 시 새로운 <p> 생성
        insertParagraphBreakAtCaret(textEl) {
            const currentBullet = this.getCurrentBulletItem();
            if (currentBullet) {
                this.handleBulletEnter(currentBullet);
                return;
            }

            const sel = window.getSelection();
            if (!sel || !sel.rangeCount) return;
            const range = sel.getRangeAt(0);
            range.deleteContents();

            let currentBlock = this.getCurrentBlock(textEl);
            if (!currentBlock) {
                const newP = document.createElement('p');
                newP.innerHTML = '<br>';
                textEl.appendChild(newP);
                this.focusBlock(newP, true);
                return;
            }

            const splitRange = document.createRange();
            splitRange.setStart(range.startContainer, range.startOffset);
            splitRange.setEnd(currentBlock, currentBlock.childNodes.length);
            const extractedFrag = splitRange.extractContents();

            const newP = document.createElement('p');
            if (currentBlock.style.textAlign) {
                newP.style.textAlign = currentBlock.style.textAlign;
            }
            if (currentBlock.style.paddingLeft) {
                newP.style.paddingLeft = currentBlock.style.paddingLeft;
            }

            const hasText = (extractedFrag.textContent || '').replace(/\u200B/g, '').trim().length > 0;
            const hasMath = extractedFrag.querySelector && !!extractedFrag.querySelector('.inline-math, .inline-graph');

            if (hasText || hasMath) {
                newP.appendChild(extractedFrag);
            }

            this.cleanupDummyBrInParagraph(currentBlock);
            this.cleanupDummyBrInParagraph(newP);

            currentBlock.after(newP);
            this.focusBlock(newP, true);
        }

        // [규칙 5]: list의 맨 앞에서 Backspace를 하면 글머리 삭제하고 일반 <p>로 복귀
        handleBackspaceAtCaret(textEl, e) {
            const sel = window.getSelection();
            if (!sel || !sel.rangeCount) return;
            const range = sel.getRangeAt(0);

            if (!range.collapsed) return;

            // 수식/그래프 뒤의 \u200B 바로 뒤에서 Backspace를 누른 경우 해당 수식/그래프 버블로 진입
            if (range.startContainer.nodeType === Node.TEXT_NODE &&
                range.startOffset === 1 &&
                range.startContainer.nodeValue.startsWith('\u200B')) {
                const prev = range.startContainer.previousSibling;
                if (prev && prev.nodeType === Node.ELEMENT_NODE) {
                    if (prev.classList.contains('inline-math')) {
                        e.preventDefault();
                        e.stopPropagation();
                        this.activateMathBubble(prev, 'end');
                        return;
                    }
                    if (prev.classList.contains('inline-graph')) {
                        e.preventDefault();
                        e.stopPropagation();
                        this.activateGraphBubble(prev, 'end');
                        return;
                    }
                }
            }

            const currentBlock = this.getCurrentBlock(textEl);
            if (!currentBlock) return;

            let bulletNode = range.startContainer;
            if (bulletNode.nodeType === Node.TEXT_NODE) bulletNode = bulletNode.parentNode;
            const currentBullet = bulletNode?.closest?.('.bullet-item') ||
                (currentBlock?.classList?.contains('bullet-item') ? currentBlock : currentBlock?.closest?.('.bullet-item'));

            if (currentBullet && textEl.contains(currentBullet)) {
                const contentEl = currentBullet.querySelector(':scope > .bullet-content');
                if (contentEl) {
                    let currentP = bulletNode?.closest?.('p');
                    if (currentP && currentP.parentNode !== contentEl) currentP = null;

                    const firstP = contentEl.querySelector(':scope > p') || contentEl.firstElementChild;
                    const isFirstP = (!currentP || currentP === firstP);

                    if (isFirstP) {
                        // [규칙 5]: list의 첫 번째 문단 맨 앞에서 Backspace -> 글머리 삭제하고 일반 <p>로 복귀
                        if (this.isCaretAtStart(currentP || contentEl)) {
                            e.preventDefault();
                            e.stopPropagation();
                            this.removeBulletItem(currentBullet);
                            return;
                        }
                    } else if (currentP && this.isCaretAtStart(currentP)) {
                        // list 내부에서 Shift+Enter로 만든 두 번째 이후 <p>의 맨 앞에서 Backspace -> 이전 문단과 병합
                        e.preventDefault();
                        e.stopPropagation();

                        const prevElem = currentP.previousElementSibling;
                        if (prevElem) {
                            const targetPrev = prevElem.tagName === 'P' ? prevElem : this.getDeepestParagraph(prevElem, true);
                            const isCurEmpty = (!currentP.textContent || currentP.textContent.replace(/\u200B/g, '').trim() === '') &&
                                !currentP.querySelector('.inline-math, .inline-graph');

                            if (isCurEmpty) {
                                currentP.remove();
                                this.focusBlock(targetPrev, false);
                                return;
                            }

                            const isPrevEmpty = (!targetPrev.textContent || targetPrev.textContent.replace(/\u200B/g, '').trim() === '') &&
                                !targetPrev.querySelector('.inline-math, .inline-graph');
                            if (isPrevEmpty && prevElem.tagName === 'P') {
                                prevElem.remove();
                                this.focusBlock(currentP, true);
                                return;
                            }

                            targetPrev.querySelectorAll('br').forEach(br => br.remove());
                            const firstMoved = currentP.firstChild;
                            while (currentP.firstChild) {
                                targetPrev.appendChild(currentP.firstChild);
                            }
                            currentP.remove();
                            this.cleanupDummyBrInParagraph(targetPrev);

                            if (firstMoved) {
                                if (firstMoved.nodeType === Node.TEXT_NODE) {
                                    const r = document.createRange();
                                    r.setStart(firstMoved, 0);
                                    r.collapse(true);
                                    sel.removeAllRanges();
                                    sel.addRange(r);
                                } else {
                                    this.placeCaretBeforeNode(firstMoved);
                                }
                            } else {
                                this.focusBlock(targetPrev, false);
                            }
                            return;
                        }
                    }
                }
                return;
            }

            if (!this.isCaretAtStart(currentBlock)) {
                return;
            }

            const prevBlock = currentBlock.previousElementSibling;
            if (!prevBlock) {
                e.preventDefault();
                return;
            }

            e.preventDefault();
            e.stopPropagation();

            const isCurEmpty = (!currentBlock.textContent || currentBlock.textContent.replace(/\u200B/g, '').trim() === '') &&
                !currentBlock.querySelector('.inline-math, .inline-graph');
            const targetPrev = this.getDeepestParagraph(prevBlock, true);

            if (isCurEmpty) {
                currentBlock.remove();
                this.focusBlock(targetPrev, false);
                return;
            }

            const isPrevEmpty = (!targetPrev.textContent || targetPrev.textContent.replace(/\u200B/g, '').trim() === '') &&
                !targetPrev.querySelector('.inline-math, .inline-graph');
            if (isPrevEmpty && prevBlock.tagName === 'P') {
                prevBlock.remove();
                this.focusBlock(currentBlock, true);
                return;
            }

            targetPrev.querySelectorAll('br').forEach(br => br.remove());

            const firstMovedChild = currentBlock.firstChild;
            while (currentBlock.firstChild) {
                targetPrev.appendChild(currentBlock.firstChild);
            }
            currentBlock.remove();
            this.cleanupDummyBrInParagraph(targetPrev);

            if (firstMovedChild) {
                if (firstMovedChild.nodeType === Node.TEXT_NODE) {
                    const r = document.createRange();
                    r.setStart(firstMovedChild, 0);
                    r.collapse(true);
                    sel.removeAllRanges();
                    sel.addRange(r);
                } else {
                    this.placeCaretBeforeNode(firstMovedChild);
                }
            } else {
                this.focusBlock(targetPrev, false);
            }
        }

        handleDeleteAtCaret(textEl, e) {
            const sel = window.getSelection();
            if (!sel || !sel.rangeCount) return;
            const range = sel.getRangeAt(0);
            if (!range.collapsed) return;

            const currentBlock = this.getCurrentBlock(textEl);
            if (!currentBlock) return;

            const targetCurrent = this.getDeepestParagraph(currentBlock, true);

            if (!this.isCaretAtEnd(targetCurrent)) return;

            const nextBlock = currentBlock.nextElementSibling;
            if (!nextBlock) return;

            e.preventDefault();
            e.stopPropagation();

            const targetNext = this.getDeepestParagraph(nextBlock, false);

            const isNextEmpty = (!targetNext.textContent || targetNext.textContent.replace(/\u200B/g, '').trim() === '') &&
                !targetNext.querySelector('.inline-math, .inline-graph');

            if (isNextEmpty) {
                nextBlock.remove();
                return;
            }

            targetCurrent.querySelectorAll('br').forEach(br => br.remove());

            const firstMovedChild = targetNext.firstChild;
            while (targetNext.firstChild) {
                targetCurrent.appendChild(targetNext.firstChild);
            }
            nextBlock.remove();
            this.cleanupDummyBrInParagraph(targetCurrent);

            if (firstMovedChild) {
                if (firstMovedChild.nodeType === Node.TEXT_NODE) {
                    const r = document.createRange();
                    r.setStart(firstMovedChild, 0);
                    r.collapse(true);
                    sel.removeAllRanges();
                    sel.addRange(r);
                } else {
                    this.placeCaretBeforeNode(firstMovedChild);
                }
            }
        }

        // =====================================================================
        // 복사 / 잘라내기 / 붙여넣기 (수식, 그래프, 글머리 기호, 서식 무손실 지원)
        // =====================================================================
        isBoundaryAtEdge(container, offset, ancestor, atStart) {
            if (!ancestor || !container || !ancestor.contains(container)) return false;
            const testRange = document.createRange();
            try {
                if (atStart) {
                    testRange.setStart(ancestor, 0);
                    testRange.setEnd(container, offset);
                } else {
                    testRange.setStart(container, offset);
                    testRange.setEnd(ancestor, ancestor.childNodes.length);
                }
            } catch (_) {
                return false;
            }
            const temp = document.createElement('div');
            temp.appendChild(testRange.cloneContents());
            temp.querySelectorAll('.trailing-soft-br').forEach(el => el.remove());
            if (temp.querySelector('.inline-math, .inline-graph')) return false;
            return temp.textContent.replace(/\u200B/g, '').trim() === '';
        }

        expandRangeForAtomicElements(textEl, range) {
            const workRange = range.cloneRange();

            const getElement = (n) => (n && n.nodeType === Node.TEXT_NODE ? n.parentNode : n);

            // 1. 원자적 인라인 요소 (.inline-math, .inline-graph) 경계 확장
            const startEl = getElement(workRange.startContainer);
            const startAtomic = startEl?.closest?.('.inline-math, .inline-graph');
            if (startAtomic && textEl.contains(startAtomic)) {
                workRange.setStartBefore(startAtomic);
            }

            const endEl = getElement(workRange.endContainer);
            const endAtomic = endEl?.closest?.('.inline-math, .inline-graph');
            if (endAtomic && textEl.contains(endAtomic)) {
                workRange.setEndAfter(endAtomic);
            }

            // 2. 글머리 기호 (.bullet-marker) 내부 선택 시 포함 확장
            const startMarker = getElement(workRange.startContainer)?.closest?.('.bullet-marker');
            if (startMarker && textEl.contains(startMarker)) {
                const bulletItem = startMarker.closest('.bullet-item');
                if (bulletItem && textEl.contains(bulletItem)) {
                    workRange.setStartBefore(bulletItem);
                } else {
                    workRange.setStartBefore(startMarker);
                }
            }

            const endMarker = getElement(workRange.endContainer)?.closest?.('.bullet-marker');
            if (endMarker && textEl.contains(endMarker)) {
                workRange.setEndAfter(endMarker);
            }

            // 3. 글머리 항목 (.bullet-item) 단위 확장
            const startBullet = getElement(workRange.startContainer)?.closest?.('.bullet-item');
            const endBullet = getElement(workRange.endContainer)?.closest?.('.bullet-item');
            const validStartBullet = (startBullet && textEl.contains(startBullet)) ? startBullet : null;
            const validEndBullet = (endBullet && textEl.contains(endBullet)) ? endBullet : null;

            if (validStartBullet && validStartBullet === validEndBullet) {
                const contentEl = validStartBullet.querySelector(':scope > .bullet-content');
                if (contentEl &&
                    this.isBoundaryAtEdge(workRange.startContainer, workRange.startOffset, contentEl, true) &&
                    this.isBoundaryAtEdge(workRange.endContainer, workRange.endOffset, contentEl, false)) {
                    workRange.selectNode(validStartBullet);
                }
            } else {
                if (validStartBullet) {
                    const contentEl = validStartBullet.querySelector(':scope > .bullet-content');
                    if (contentEl && this.isBoundaryAtEdge(workRange.startContainer, workRange.startOffset, contentEl, true)) {
                        workRange.setStartBefore(validStartBullet);
                    }
                }
                if (validEndBullet && validEndBullet !== validStartBullet) {
                    const contentEl = validEndBullet.querySelector(':scope > .bullet-content');
                    if (contentEl && this.isBoundaryAtEdge(workRange.endContainer, workRange.endOffset, contentEl, false)) {
                        workRange.setEndAfter(validEndBullet);
                    }
                }
            }

            return workRange;
        }

        isNodeEmptyBlock(el) {
            if (!el) return true;
            if (el.querySelector('.inline-math, .inline-graph, .bullet-item')) return false;
            return (el.textContent || '').replace(/\u200B/g, '').trim() === '';
        }

        cleanClonedSelectionContainer(container, workRange) {
            // 1. marker가 빠진 잘린 .bullet-item unwrap
            let foundBrokenBullet = true;
            while (foundBrokenBullet) {
                foundBrokenBullet = false;
                const bullets = container.querySelectorAll('.bullet-item');
                for (const b of bullets) {
                    if (!b.querySelector(':scope > .bullet-marker')) {
                        const contentEl = b.querySelector(':scope > .bullet-content');
                        const frag = document.createDocumentFragment();
                        const source = contentEl || b;
                        while (source.firstChild) frag.appendChild(source.firstChild);
                        b.replaceWith(frag);
                        foundBrokenBullet = true;
                        break;
                    }
                }
            }

            // 2. .bullet-item 밖에 고립된 .bullet-content unwrap
            let foundOrphanContent = true;
            while (foundOrphanContent) {
                foundOrphanContent = false;
                const contents = container.querySelectorAll('.bullet-content');
                for (const c of contents) {
                    if (!c.parentElement || !c.parentElement.classList.contains('bullet-item')) {
                        const frag = document.createDocumentFragment();
                        while (c.firstChild) frag.appendChild(c.firstChild);
                        c.replaceWith(frag);
                        foundOrphanContent = true;
                        break;
                    }
                }
            }

            // 3. 다음 블록 시작(offset 0)에서 끊겨 생긴 빈 마지막 <p> 유령 블록 제거
            if (workRange && workRange.endOffset === 0 && container.childElementCount > 1) {
                const last = container.lastElementChild;
                if (last && last.tagName === 'P' && this.isNodeEmptyBlock(last)) {
                    last.remove();
                }
            }

            // 4. 블록 여부 판별
            const children = Array.from(container.children);
            const hasBulletChild = children.some(el => el.classList.contains('bullet-item'));
            const pChildren = children.filter(el => el.tagName === 'P');
            const hasStyledSingleP = pChildren.length === 1 && children.length === 1 && Boolean(
                pChildren[0].style.textAlign || pChildren[0].style.paddingLeft || pChildren[0].style.marginBottom
            );

            // 서로 다른 블록을 가로질렀는지 확인
            let spannedMultipleBlocks = false;
            if (workRange) {
                const getBlockAncestor = (n) => {
                    const el = n && n.nodeType === Node.TEXT_NODE ? n.parentNode : n;
                    return el?.closest?.('p, .bullet-item') || null;
                };
                const startBlk = getBlockAncestor(workRange.startContainer);
                const endBlk = getBlockAncestor(workRange.endContainer);
                if (startBlk && endBlk && startBlk !== endBlk) {
                    spannedMultipleBlocks = true;
                }
            }

            const isBlock = hasBulletChild || pChildren.length > 1 || hasStyledSingleP || spannedMultipleBlocks;

            // 단일 무스타일 <p>만 들어 있는 인라인 선택이면 <p>를 풀어 인라인 HTML로 유지
            if (!isBlock && children.length === 1 && container.firstElementChild.tagName === 'P') {
                const onlyP = container.firstElementChild;
                const hasOtherText = Array.from(container.childNodes).some(
                    n => n.nodeType === Node.TEXT_NODE && (n.nodeValue || '').replace(/\u200B/g, '').length > 0
                );
                if (!hasOtherText) {
                    const frag = document.createDocumentFragment();
                    while (onlyP.firstChild) frag.appendChild(onlyP.firstChild);
                    onlyP.replaceWith(frag);
                }
            }

            return { isBlock };
        }

        serializeNodeToPlainText(node, indentLevel = 0) {
            if (!node) return '';
            if (node.nodeType === Node.TEXT_NODE) {
                return (node.nodeValue || '').replace(/\u200B/g, '');
            }
            if (node.nodeType !== Node.ELEMENT_NODE) return '';

            const tag = node.tagName.toLowerCase();
            if (tag === 'br') return '\n';

            if (node.classList.contains('inline-math')) {
                const latex = (node.dataset.latex || '').trim();
                return latex ? `$${latex}$` : '';
            }
            if (node.classList.contains('inline-graph')) {
                const tikz = (node.dataset.tikz || '').trim();
                return tikz ? `\\begin{tikzpicture}\n${tikz}\n\\end{tikzpicture}` : '';
            }
            if (node.classList.contains('katex') || node.classList.contains('katex-html') || node.classList.contains('trailing-soft-br')) {
                return '';
            }

            if (node.classList.contains('bullet-item')) {
                const markerEl = node.querySelector(':scope > .bullet-marker');
                const contentEl = node.querySelector(':scope > .bullet-content');
                const marker = markerEl ? (markerEl.textContent || '').replace(/\u200B/g, '').trim() : '•';
                const prefix = '  '.repeat(indentLevel) + (marker ? `${marker} ` : '');
                if (!contentEl) return prefix.trimEnd();

                const childLines = [];
                Array.from(contentEl.children).forEach((child, idx) => {
                    if (child.classList.contains('bullet-item')) {
                        childLines.push(this.serializeNodeToPlainText(child, indentLevel + 1));
                    } else if (child.tagName === 'P') {
                        const txt = this.serializeInlineChildrenToPlainText(child);
                        childLines.push(idx === 0 ? prefix + txt : '  '.repeat(indentLevel + 1) + txt);
                    }
                });
                if (childLines.length === 0) {
                    return prefix + this.serializeInlineChildrenToPlainText(contentEl);
                }
                if (contentEl.firstElementChild && contentEl.firstElementChild.classList.contains('bullet-item')) {
                    return prefix.trimEnd() + '\n' + childLines.join('\n');
                }
                return childLines.join('\n');
            }

            return this.serializeInlineChildrenToPlainText(node, indentLevel);
        }

        serializeInlineChildrenToPlainText(el, indentLevel = 0) {
            const parts = [];
            Array.from(el.childNodes).forEach(child => {
                parts.push(this.serializeNodeToPlainText(child, indentLevel));
            });
            return parts.join('');
        }

        serializeContainerToPlainText(container, indentLevel = 0) {
            if (!container) return '';
            const hasBlockChildren = Array.from(container.children).some(
                el => el.tagName === 'P' || el.classList.contains('bullet-item')
            );
            if (!hasBlockChildren) {
                return this.serializeInlineChildrenToPlainText(container, indentLevel);
            }
            const lines = [];
            Array.from(container.childNodes).forEach(child => {
                if (child.nodeType === Node.TEXT_NODE) {
                    const txt = (child.nodeValue || '').replace(/\u200B/g, '');
                    if (txt.trim()) lines.push(txt);
                } else if (child.nodeType === Node.ELEMENT_NODE) {
                    if (child.tagName === 'P' || child.classList.contains('bullet-item')) {
                        lines.push(this.serializeNodeToPlainText(child, indentLevel));
                    } else {
                        const txt = this.serializeNodeToPlainText(child, indentLevel);
                        if (txt) lines.push(txt);
                    }
                }
            });
            return lines.join('\n');
        }

        serializeSelectionForClipboard(textEl) {
            const sel = window.getSelection();
            if (!sel || !sel.rangeCount || sel.isCollapsed) return null;
            const range = sel.getRangeAt(0);
            if (!textEl.contains(range.commonAncestorContainer)) return null;

            const workRange = this.expandRangeForAtomicElements(textEl, range);
            const tempDiv = document.createElement('div');
            tempDiv.appendChild(workRange.cloneContents());

            const { isBlock } = this.cleanClonedSelectionContainer(tempDiv, workRange);
            const plainText = this.serializeContainerToPlainText(tempDiv.cloneNode(true));
            const cleanHtml = serializeHtmlToText(tempDiv);

            return { workRange, isBlock, cleanHtml, plainText };
        }

        deleteRangeCleanly(textEl, workRange) {
            if (!textEl || !workRange) return;

            workRange.deleteContents();

            // 비어버린 .bullet-item 정리 (단, textEl의 유일한 요소인 경우는 유지)
            let removedAny = true;
            while (removedAny) {
                removedAny = false;
                const bullets = Array.from(textEl.querySelectorAll('.bullet-item'));
                for (let i = bullets.length - 1; i >= 0; i--) {
                    const b = bullets[i];
                    if (b === textEl.firstElementChild && textEl.children.length === 1) continue;
                    const contentEl = b.querySelector(':scope > .bullet-content');
                    if (!contentEl || this.isNodeEmptyBlock(contentEl)) {
                        const parent = b.parentNode;
                        b.remove();
                        if (parent && parent.classList && parent.classList.contains('bullet-content') && !parent.children.length) {
                            parent.innerHTML = '<p><br></p>';
                        }
                        removedAny = true;
                        break;
                    }
                }
            }

            if (!textEl.children.length || textEl.innerHTML.trim() === '') {
                textEl.innerHTML = '<p><br></p>';
                this.placeCaretAtNodeStart(textEl.firstElementChild);
                return;
            }

            this.normalizeBlocks(textEl);

            const sel = window.getSelection();
            if (sel && sel.rangeCount > 0) {
                const r = sel.getRangeAt(0);
                let container = r.startContainer;
                const el = container.nodeType === Node.TEXT_NODE ? container.parentNode : container;
                const p = el?.closest?.('p');
                if (p && textEl.contains(p)) {
                    if (!p.childNodes.length || (p.textContent.replace(/\u200B/g, '') === '' && !p.querySelector('.inline-math, .inline-graph'))) {
                        p.innerHTML = '<br>';
                        this.placeCaretAtNodeStart(p);
                        return;
                    }
                    r.collapse(true);
                    sel.removeAllRanges();
                    sel.addRange(r);
                    return;
                }
            }

            this.placeCaretAtNodeStart(textEl.firstElementChild);
        }

        insertPastedInlineHtml(textEl, cleanInlineHtml) {
            if (!textEl || !cleanInlineHtml) return;
            textEl.focus();
            this.normalizeBlocks(textEl);

            const sel = window.getSelection();
            let range = null;
            if (sel && sel.rangeCount > 0 && textEl.contains(sel.getRangeAt(0).commonAncestorContainer)) {
                range = sel.getRangeAt(0);
            } else {
                this.placeCaretAtEnd(textEl);
                range = window.getSelection().getRangeAt(0);
            }

            const tempDiv = document.createElement('div');
            tempDiv.innerHTML = parseMathToHtml(`<p>${cleanInlineHtml}</p>`);
            const wrapperP = tempDiv.querySelector('p');
            const nodesToInsert = wrapperP ? Array.from(wrapperP.childNodes) : Array.from(tempDiv.childNodes);

            // 빈 <br>만 들어 있는 <p>에 삽입하는 경우 <br> 제거
            if (nodesToInsert.length === 1 && nodesToInsert[0].tagName === 'BR') {
                return;
            }

            const startEl = range.startContainer.nodeType === Node.TEXT_NODE ? range.startContainer.parentNode : range.startContainer;
            const currentP = startEl?.closest?.('p');
            if (currentP && textEl.contains(currentP)) {
                this.cleanupDummyBrInParagraph(currentP);
                // cleanup 후 range 보정
                if (currentP.childNodes.length === 1 && currentP.firstChild.tagName === 'BR') {
                    currentP.innerHTML = '';
                    range = document.createRange();
                    range.setStart(currentP, 0);
                    range.collapse(true);
                }
            }

            const frag = document.createDocumentFragment();
            let lastInserted = null;
            nodesToInsert.forEach(n => {
                lastInserted = n;
                frag.appendChild(n);
            });

            range.insertNode(frag);

            this.initMathInContainer(textEl);
            this.initGraphInContainer(textEl);
            this.initBulletsInContainer(textEl);

            if (currentP && textEl.contains(currentP)) {
                this.cleanupDummyBrInParagraph(currentP);
            }

            if (lastInserted && lastInserted.parentNode) {
                if (lastInserted.nodeType === Node.TEXT_NODE) {
                    const nextRange = document.createRange();
                    nextRange.setStart(lastInserted, lastInserted.nodeValue.length);
                    nextRange.collapse(true);
                    sel.removeAllRanges();
                    sel.addRange(nextRange);
                } else {
                    this.placeCaretAfterNode(lastInserted);
                }
            }
        }

        insertPastedBlockHtml(textEl, cleanBlockHtml) {
            if (!textEl || !cleanBlockHtml) return;
            textEl.focus();
            this.normalizeBlocks(textEl);

            const tempDiv = document.createElement('div');
            tempDiv.innerHTML = parseMathToHtml(cleanBlockHtml);
            const pastedBlocks = Array.from(tempDiv.children).filter(
                el => el.tagName === 'P' || el.classList.contains('bullet-item')
            );
            if (!pastedBlocks.length) {
                this.insertPastedInlineHtml(textEl, cleanBlockHtml);
                return;
            }

            const sel = window.getSelection();
            if (!sel || !sel.rangeCount || !textEl.contains(sel.getRangeAt(0).commonAncestorContainer)) {
                this.placeCaretAtEnd(textEl);
            }
            const range = sel.getRangeAt(0);
            const startEl = range.startContainer.nodeType === Node.TEXT_NODE ? range.startContainer.parentNode : range.startContainer;
            let currentP = startEl?.closest?.('p');

            if (!currentP || !textEl.contains(currentP)) {
                const last = textEl.lastElementChild;
                currentP = last ? this.getDeepestParagraph(last, true) : null;
                if (!currentP) {
                    textEl.innerHTML = '<p><br></p>';
                    currentP = textEl.firstElementChild;
                }
            }

            const parentContainer = currentP.parentNode;
            let caretAnchor = null;
            let caretBeforeAfterFrag = null;

            const isCurrentPEmpty = this.isNodeEmptyBlock(currentP);

            if (isCurrentPEmpty) {
                // 빈 문단에 붙여넣는 경우: 현재 빈 <p>를 붙여넣은 블록들로 직접 교체
                let ref = currentP;
                pastedBlocks.forEach(blk => {
                    parentContainer.insertBefore(blk, ref);
                });
                const lastPasted = pastedBlocks[pastedBlocks.length - 1];
                currentP.remove();
                caretAnchor = lastPasted;
            } else {
                // 기존 내용이 있는 문단: 커서 기준으로 앞/뒤 분할
                const tailRange = document.createRange();
                tailRange.setStart(range.startContainer, range.startOffset);
                tailRange.setEnd(currentP, currentP.childNodes.length);
                const afterFrag = tailRange.extractContents();

                const tempAfterCheck = document.createElement('div');
                tempAfterCheck.appendChild(afterFrag.cloneNode(true));
                const afterEmpty = this.isNodeEmptyBlock(tempAfterCheck);
                const beforeEmpty = this.isNodeEmptyBlock(currentP);

                const lastPasted = pastedBlocks[pastedBlocks.length - 1];

                if (pastedBlocks[0].tagName === 'P' && !beforeEmpty) {
                    while (pastedBlocks[0].firstChild) {
                        currentP.appendChild(pastedBlocks[0].firstChild);
                    }
                    let insertAfter = currentP;
                    for (let i = 1; i < pastedBlocks.length; i++) {
                        insertAfter.after(pastedBlocks[i]);
                        insertAfter = pastedBlocks[i];
                    }
                    this.cleanupDummyBrInParagraph(currentP);
                    if (!afterEmpty) {
                        if (insertAfter.tagName === 'P') {
                            caretBeforeAfterFrag = insertAfter.lastChild || null;
                            insertAfter.appendChild(afterFrag);
                            this.cleanupDummyBrInParagraph(insertAfter);
                        } else {
                            const tailP = document.createElement('p');
                            tailP.appendChild(afterFrag);
                            this.cleanupDummyBrInParagraph(tailP);
                            insertAfter.after(tailP);
                            caretAnchor = tailP;
                        }
                    } else {
                        caretAnchor = insertAfter;
                    }
                } else if (beforeEmpty) {
                    pastedBlocks.forEach(blk => {
                        parentContainer.insertBefore(blk, currentP);
                    });
                    if (afterEmpty) {
                        currentP.remove();
                        caretAnchor = lastPasted;
                    } else {
                        currentP.innerHTML = '';
                        currentP.appendChild(afterFrag);
                        this.cleanupDummyBrInParagraph(currentP);
                        caretAnchor = lastPasted;
                    }
                } else {
                    let insertAfter = currentP;
                    pastedBlocks.forEach(blk => {
                        insertAfter.after(blk);
                        insertAfter = blk;
                    });
                    if (!afterEmpty) {
                        if (insertAfter.tagName === 'P') {
                            caretBeforeAfterFrag = insertAfter.lastChild || null;
                            insertAfter.appendChild(afterFrag);
                            this.cleanupDummyBrInParagraph(insertAfter);
                        } else {
                            const tailP = document.createElement('p');
                            tailP.appendChild(afterFrag);
                            this.cleanupDummyBrInParagraph(tailP);
                            insertAfter.after(tailP);
                            caretAnchor = tailP;
                        }
                    } else {
                        caretAnchor = insertAfter;
                    }
                }
            }

            this.normalizeBlocks(textEl);
            this.initMathInContainer(textEl);
            this.initGraphInContainer(textEl);
            this.initBulletsInContainer(textEl);

            if (caretBeforeAfterFrag && caretBeforeAfterFrag.parentNode) {
                if (caretBeforeAfterFrag.nodeType === Node.TEXT_NODE) {
                    const r = document.createRange();
                    r.setStart(caretBeforeAfterFrag, caretBeforeAfterFrag.nodeValue.length);
                    r.collapse(true);
                    sel.removeAllRanges();
                    sel.addRange(r);
                } else {
                    this.placeCaretAfterNode(caretBeforeAfterFrag);
                }
            } else if (caretAnchor && caretAnchor.isConnected) {
                const targetP = this.getDeepestParagraph(caretAnchor, true);
                this.focusBlock(targetP, false);
            }
        }

        extractNoteClipboardPayload(clipboardData) {
            if (!clipboardData) return null;

            const custom = clipboardData.getData('application/x-note-html');
            if (custom) {
                try {
                    const parsed = JSON.parse(custom);
                    if (parsed && typeof parsed.html === 'string') {
                        return { isBlock: Boolean(parsed.isBlock), html: parsed.html };
                    }
                } catch (_) { }
            }

            const html = clipboardData.getData('text/html');
            if (html && html.includes('data-note-clipboard="1"')) {
                const temp = document.createElement('div');
                temp.innerHTML = html;
                const marker = temp.querySelector('[data-note-clipboard="1"]');
                if (marker) {
                    return {
                        isBlock: marker.dataset.isBlock === '1',
                        html: marker.innerHTML
                    };
                }
            }

            return null;
        }

        insertPlainTextWithRichTokens(textEl, pasteText) {
            const hasTikz = /\\begin\{tikzpicture\}[\s\S]*?\\end\{tikzpicture\}/i.test(pasteText);
            const hasMath = /(?<!\\)\$\$[\s\S]+?(?<!\\)\$\$|(?<!\\)\\\[[\s\S]+?(?<!\\)\\\]|(?<!\\)\$(?!\$)[^\n$]+?(?<!\\)\$/.test(pasteText);

            if (!hasTikz && !hasMath) {
                const lines = pasteText.split(/\r?\n/);
                if (lines.length === 1) {
                    document.execCommand('insertText', false, lines[0]);
                } else {
                    for (let i = 0; i < lines.length; i++) {
                        if (i > 0) {
                            const currentBullet = this.getCurrentBulletItem();
                            if (currentBullet) {
                                this.handleBulletShiftEnter(currentBullet);
                            } else {
                                this.insertParagraphBreakAtCaret(textEl);
                            }
                        }
                        if (lines[i]) {
                            document.execCommand('insertText', false, lines[i]);
                        }
                    }
                }
                return;
            }

            // TikZ 블록이 여러 줄을 포함하므로 먼저 마스킹한 뒤 줄바꿈 분할
            const tikzTokens = [];
            const masked = pasteText.replace(/\\begin\{tikzpicture\}[\s\S]*?\\end\{tikzpicture\}/gi, (match) => {
                const token = `___PASTE_TIKZ_${tikzTokens.length}___`;
                tikzTokens.push(match);
                return token;
            });

            const lines = masked.split(/\r?\n/);
            for (let i = 0; i < lines.length; i++) {
                if (i > 0) {
                    const currentBullet = this.getCurrentBulletItem();
                    if (currentBullet) {
                        this.handleBulletShiftEnter(currentBullet);
                    } else {
                        this.insertParagraphBreakAtCaret(textEl);
                    }
                }
                if (lines[i]) {
                    let lineHtml = escapeHtmlAttr(lines[i]);
                    tikzTokens.forEach((rawTikz, idx) => {
                        lineHtml = lineHtml.split(`___PASTE_TIKZ_${idx}___`).join(rawTikz);
                    });
                    this.insertPastedInlineHtml(textEl, lineHtml);
                }
            }
        }

        bindTextEvents(textEl, nodeEl) {
            if (textEl._hasEditListeners) return;
            textEl._hasEditListeners = true;

            // 이벤트 위임: 수식, 그래프, 글머리 마커 클릭 이벤트 통합 처리
            textEl.addEventListener('click', (e) => {
                if (!nodeEl.classList.contains('is-editing')) return;
                const sel = window.getSelection();
                if (sel && !sel.isCollapsed) return;

                const mathSpan = e.target.closest('.inline-math');
                if (mathSpan && textEl.contains(mathSpan)) {
                    e.stopPropagation();
                    this.activateMathBubble(mathSpan, 'end');
                    return;
                }

                const graphSpan = e.target.closest('.inline-graph');
                if (graphSpan && textEl.contains(graphSpan)) {
                    e.stopPropagation();
                    this.activateGraphBubble(graphSpan, 'end');
                    return;
                }

                const markerEl = e.target.closest('.bullet-marker');
                if (markerEl && textEl.contains(markerEl)) {
                    e.stopPropagation();
                    this.activateMarkerBubble(markerEl);
                    return;
                }
            });

            // 타이핑(input) 최적화: 전체 DOM 순회 대신 현재 커서 위치의 블록만 O(1) 검사
            textEl.addEventListener('input', () => {
                // 전체 삭제(Ctrl+A -> Backspace 등)로 인해 노드가 완전히 빈 경우 표준 블록 구조 복원
                if (!textEl.children.length || textEl.innerHTML.trim() === '' || textEl.innerHTML.trim() === '<br>') {
                    textEl.innerHTML = '<p><br></p>';
                    this.placeCaretAtNodeStart(textEl.firstElementChild);
                    return;
                }

                const sel = window.getSelection();
                if (!sel || !sel.rangeCount) return;
                let node = sel.anchorNode;
                if (!node) return;
                if (node.nodeType === Node.TEXT_NODE) node = node.parentNode;

                const currentP = node.closest ? node.closest('p') : null;
                if (currentP && textEl.contains(currentP)) {
                    const hasText = (currentP.textContent || '').replace(/\u200B/g, '').trim().length > 0;
                    const hasInlineObj = !!currentP.querySelector('.inline-math, .inline-graph');
                    if (hasText || hasInlineObj) {
                        currentP.querySelectorAll('br').forEach(br => br.remove());
                    }
                }

                const currentBc = node.closest ? node.closest('.bullet-content') : null;
                if (currentBc && textEl.contains(currentBc)) {
                    if (!currentBc.children.length) {
                        currentBc.innerHTML = '<p><br></p>';
                    }
                }
            });

            textEl.addEventListener('keydown', (e) => {
                if (e.key === 'Tab') {
                    e.preventDefault();
                    e.stopPropagation();
                    this.applyIndent(e.shiftKey ? -1 : 1);
                    return;
                }

                if (e.altKey && !e.ctrlKey && !e.metaKey && !e.shiftKey) {
                    if (e.key === 'ArrowDown') {
                        e.preventDefault();
                        e.stopPropagation();
                        this.applyBottomMargin(0.25);
                        return;
                    }
                    if (e.key === 'ArrowUp') {
                        e.preventDefault();
                        e.stopPropagation();
                        this.applyBottomMargin(-0.25);
                        return;
                    }
                }

                if ((e.shiftKey && (e.code === 'Digit4' || e.key === '$')) || e.key === '$') {
                    e.preventDefault();
                    e.stopPropagation();
                    this.insertNewMathAtCaret();
                    return;
                }

                if (e.key === 'ArrowRight') {
                    const nextMath = this.getNextSiblingInlineMath();
                    if (nextMath) {
                        e.preventDefault();
                        e.stopPropagation();
                        this.activateMathBubble(nextMath, 'start');
                        return;
                    }
                    const nextGraph = this.getNextSiblingInlineGraph();
                    if (nextGraph) {
                        e.preventDefault();
                        e.stopPropagation();
                        this.activateGraphBubble(nextGraph, 'start');
                        return;
                    }
                }

                if (e.key === 'ArrowLeft') {
                    const prevMath = this.getPrevSiblingInlineMath();
                    if (prevMath) {
                        e.preventDefault();
                        e.stopPropagation();
                        this.activateMathBubble(prevMath, 'end');
                        return;
                    }
                    const prevGraph = this.getPrevSiblingInlineGraph();
                    if (prevGraph) {
                        e.preventDefault();
                        e.stopPropagation();
                        this.activateGraphBubble(prevGraph, 'end');
                        return;
                    }
                }

                // [규칙 1 & 규칙 3]:
                // - 일반 문단: Shift+Enter든 Enter든 새로운 <p> 생성
                // - list 내부: Shift+Enter는 list 안에서 새 <p> 생성, Enter는 다음 list(.bullet-item) 생성
                if (e.key === 'Enter') {
                    e.preventDefault();
                    e.stopPropagation();
                    const currentBullet = this.getCurrentBulletItem();
                    if (currentBullet) {
                        if (e.shiftKey) {
                            this.handleBulletShiftEnter(currentBullet);
                        } else {
                            this.handleBulletEnter(currentBullet);
                        }
                    } else {
                        this.insertParagraphBreakAtCaret(textEl);
                    }
                    return;
                }

                if (e.key === 'Backspace') {
                    this.handleBackspaceAtCaret(textEl, e);
                    return;
                }

                if (e.key === 'Delete') {
                    this.handleDeleteAtCaret(textEl, e);
                    return;
                }

                if (e.key === 'Escape') {
                    e.preventDefault();
                    e.stopPropagation();
                    this.stopEditing(nodeEl);
                    return;
                }

                if ((e.ctrlKey || e.metaKey) && !e.altKey) {
                    const key = e.key.toLowerCase();
                    if (key === 'l') {
                        e.preventDefault();
                        e.stopPropagation();
                        this.applyAlignment('left');
                        return;
                    }
                    if (key === 'e') {
                        e.preventDefault();
                        e.stopPropagation();
                        this.applyAlignment('center');
                        return;
                    }
                    if (key === 'r') {
                        e.preventDefault();
                        e.stopPropagation();
                        this.applyAlignment('right');
                        return;
                    }
                }

                if ((e.ctrlKey || e.metaKey) && !e.shiftKey && !e.altKey) {
                    const key = e.key.toLowerCase();
                    if (key === 'b') {
                        e.preventDefault();
                        e.stopPropagation();
                        this.applyFormat('bold');
                        return;
                    }
                    if (key === 'i') {
                        e.preventDefault();
                        e.stopPropagation();
                        this.applyFormat('italic');
                        return;
                    }
                    if (key === 'u') {
                        e.preventDefault();
                        e.stopPropagation();
                        this.applyFormat('underline');
                        return;
                    }
                }
            });

            textEl.addEventListener('copy', (e) => {
                const payload = this.serializeSelectionForClipboard(textEl);
                if (!payload) return;

                e.preventDefault();
                if (e.clipboardData) {
                    e.clipboardData.setData('application/x-note-html', JSON.stringify({
                        isBlock: payload.isBlock,
                        html: payload.cleanHtml
                    }));
                    e.clipboardData.setData('text/html', `<div data-note-clipboard="1" data-is-block="${payload.isBlock ? '1' : '0'}">${payload.cleanHtml}</div>`);
                    e.clipboardData.setData('text/plain', payload.plainText);
                }
            });

            textEl.addEventListener('cut', (e) => {
                const payload = this.serializeSelectionForClipboard(textEl);
                if (!payload) return;

                e.preventDefault();
                if (e.clipboardData) {
                    e.clipboardData.setData('application/x-note-html', JSON.stringify({
                        isBlock: payload.isBlock,
                        html: payload.cleanHtml
                    }));
                    e.clipboardData.setData('text/html', `<div data-note-clipboard="1" data-is-block="${payload.isBlock ? '1' : '0'}">${payload.cleanHtml}</div>`);
                    e.clipboardData.setData('text/plain', payload.plainText);
                }
                this.deleteRangeCleanly(textEl, payload.workRange);
            });

            textEl.addEventListener('paste', (e) => {
                e.preventDefault();
                const clipboardData = e.clipboardData || window.clipboardData;

                // 기존 선택 영역이 있으면 원자적 경계 포함해 깔끔히 삭제
                const sel = window.getSelection();
                if (sel && sel.rangeCount > 0 && !sel.isCollapsed) {
                    const currentRange = sel.getRangeAt(0);
                    if (textEl.contains(currentRange.commonAncestorContainer)) {
                        const expanded = this.expandRangeForAtomicElements(textEl, currentRange);
                        this.deleteRangeCleanly(textEl, expanded);
                    }
                }

                // 1. 앱 내부 복사 페이로드 (수식 / 그래프 / 글머리 기호 / 서식 무손실)
                const notePayload = this.extractNoteClipboardPayload(clipboardData);
                if (notePayload) {
                    if (notePayload.isBlock) {
                        this.insertPastedBlockHtml(textEl, notePayload.html);
                    } else {
                        this.insertPastedInlineHtml(textEl, notePayload.html);
                    }
                    return;
                }

                // 2. 외부 일반 텍스트 붙여넣기 ($...$, TikZ 자동 인식)
                const pasteText = clipboardData?.getData('text/plain') || '';
                if (!pasteText) return;
                this.insertPlainTextWithRichTokens(textEl, pasteText);
            });
        }

        startEditing(nodeEl, clientX, clientY) {
            if (!nodeEl || nodeEl.classList.contains('is-editing')) return;

            if (this.activeNode && this.activeNode !== nodeEl) {
                this.stopEditing(this.activeNode);
            }

            if (this.historyManager) {
                this.textEditingInitialSnapshot = this.historyManager.captureSnapshot();
            }

            this.activeNode = nodeEl;
            nodeEl.classList.add('is-editing');

            const textEl = nodeEl.querySelector('.node-text');
            if (!textEl) return;

            const item = this.store.elementsMap.get(nodeEl.id);
            if (item && !item.isRendered) {
                this.store.renderSingleNode(item);
            }
            const initialText = (item && item.text !== undefined) ? item.text : '';

            textEl.contentEditable = 'true';
            if (!textEl.childNodes.length) {
                textEl.innerHTML = parseMathToHtml(initialText);
            }
            this.normalizeBlocks(textEl);

            this.bindTextEvents(textEl, nodeEl);
            this.initMathInContainer(textEl);
            this.initGraphInContainer(textEl);
            this.initBulletsInContainer(textEl);

            if (clientX !== undefined && clientY !== undefined) {
                this.placeCaretAtPoint(textEl, clientX, clientY);
            } else {
                this.placeCaretAtEnd(textEl);
            }

            window.startNodeTextEditingGlobal = (n) => this.startEditing(n);
        }

        stopEditing(nodeEl = this.activeNode) {
            if (!nodeEl || !nodeEl.classList.contains('is-editing')) return;

            if (this.activeMathTarget) {
                this.deactivateMathBubble(true, 'none');
            }
            if (this.activeGraphTarget) {
                this.deactivateGraphBubble(true, 'none');
            }
            if (this.activeMarkerTarget) {
                this.deactivateMarkerBubble(true);
            }

            nodeEl.classList.remove('is-editing');
            const textEl = nodeEl.querySelector('.node-text');

            let newText = '';
            if (textEl) {
                textEl.contentEditable = 'false';
                newText = serializeHtmlToText(textEl);
            }

            window.getSelection()?.removeAllRanges();

            const item = this.store.elementsMap.get(nodeEl.id);
            if (item) {
                item.text = newText;
            }

            if (this.textEditingInitialSnapshot && this.historyManager) {
                this.historyManager.pushUndoSnapshot(this.textEditingInitialSnapshot);
                this.textEditingInitialSnapshot = null;
            }

            if (this.activeNode === nodeEl) {
                this.activeNode = null;
            }
        }
    }

    // =========================================================================
    // 7. 생성 모드 관리자 (Add Mode Manager)
    // =========================================================================
    class AddModeManager {
        constructor(store, selectionManager, textEditor) {
            this.store = store;
            this.selectionManager = selectionManager;
            this.textEditor = textEditor;
            this.currentMode = null; // 'node' | null
            this.interactionManager = null;

            this.cancelBtn = document.getElementById('add-mode-cancel-btn');
            this.addNodeBtn = document.getElementById('add-node-btn');

            this.init();
        }

        init() {
            if (this.cancelBtn) {
                this.cancelBtn.addEventListener('click', (e) => {
                    e.stopPropagation();
                    e.preventDefault();
                    this.setMode(null);
                });
                this.cancelBtn.addEventListener('pointerdown', (e) => {
                    e.stopPropagation();
                });
            }

            if (this.addNodeBtn) {
                this.addNodeBtn.addEventListener('click', (e) => {
                    e.stopPropagation();
                    this.setMode(this.currentMode === 'node' ? null : 'node');
                });
            }
        }

        setMode(mode) {
            this.currentMode = mode;
            if (mode === 'node') {
                if (this.selectionManager) {
                    this.selectionManager.clear();
                }
                document.body.classList.add('add-mode-active');
                this.addNodeBtn?.classList.add('active');
            } else {
                this.currentMode = null;
                document.body.classList.remove('add-mode-active');
                this.addNodeBtn?.classList.remove('active');

                // 진행 중이던 그리기 프리뷰 정리
                if (this.interactionManager) {
                    this.interactionManager.cancelDraw();
                }
            }
        }
    }

    // =========================================================================
    // 8. 통합 인터랙션 관리자 (Interaction & Transform Manager)
    //    - 휠 클릭 이동(Pan)
    //    - 빈 공간 드래그 시 사각형 영역 선택(Marquee)
    //    - 선택된 노드 드래그 다중 이동
    //    - 노드 리사이즈 핸들 드래그 크기 조절
    //    - 더블클릭 / Enter 텍스트 편집
    // =========================================================================
    class InteractionManager {
        constructor(viewport, store, selectionManager, textEditor, addModeManager, historyManager = null, dataManager = null) {
            this.viewport = viewport;
            this.store = store;
            this.selectionManager = selectionManager;
            this.textEditor = textEditor;
            this.addModeManager = addModeManager;
            this.historyManager = historyManager;
            this.dataManager = dataManager;

            // 드래그 생성 상태 { type, pointerId, startCellX, startCellY, element }
            this.drawInfo = null;

            // 노드 4모서리 edge 연결/재연결 상태
            this.edgeConnectData = null;

            // edge 꺾임 제어점 드래그 상태
            this.edgeBendData = null;

            // 마키 영역 선택 DOM
            this.marqueeEl = document.getElementById('selection-marquee');

            // 캔버스 컨텍스트 메뉴 (우클릭 / 터치 롱프레스)
            this.contextMenuEl = document.getElementById('canvas-context-menu');
            this.contextMenuGridPos = { x: 0, y: 0 };
            this.longPressTimer = null;
            this.touchStartPos = { x: 0, y: 0 };

            // 터치 2손가락 핀치 줌 / 패닝 제스처 상태
            this.activeTouches = new Map();
            this.touchStartData = null;

            this.bindEvents();
        }

        getTouchMidpointAndDistance() {
            const points = Array.from(this.activeTouches.values());
            if (points.length < 2) return null;
            const p1 = points[0];
            const p2 = points[1];
            return {
                midX: (p1.clientX + p2.clientX) / 2,
                midY: (p1.clientY + p2.clientY) / 2,
                distance: Math.hypot(p2.clientX - p1.clientX, p2.clientY - p1.clientY)
            };
        }

        cancelDraw() {
            if (this.drawInfo) {
                if (this.drawInfo.pointerId !== undefined) {
                    try { document.body.releasePointerCapture(this.drawInfo.pointerId); } catch (_) { }
                }
                if (this.drawInfo.element) {
                    this.drawInfo.element.remove();
                }
                this.drawInfo = null;
                this.viewport.hideTooltip();
            }
        }

        clearSnapHighlight() {
            document.querySelectorAll('.node-anchor.is-snap-target').forEach(el => {
                el.classList.remove('is-snap-target');
            });
        }

        updateSnapHighlight(snapTarget) {
            this.clearSnapHighlight();
            if (snapTarget) {
                const nodeEl = document.getElementById(snapTarget.nodeId);
                const anchorEl = nodeEl?.querySelector(`.node-anchor-${snapTarget.side}`);
                if (anchorEl) {
                    anchorEl.classList.add('is-snap-target');
                }
            }
        }

        findEdgeSnapTarget(gridX, gridY, excludeNodeId) {
            const ANCHOR_SNAP_RADIUS = 1.2;

            let bestAnchor = null;
            let bestDist = ANCHOR_SNAP_RADIUS;

            // 1. 4모서리 앵커 핸들 근처 직접 스냅 우선
            this.store.elementsMap.forEach(item => {
                if (item.type !== 'node' || item.id === excludeNodeId) return;
                for (const side of ANCHOR_SIDES) {
                    const pt = this.store.getNodeAnchorPoint(item, side);
                    if (!pt) continue;
                    const dist = Math.hypot(gridX - pt.x, gridY - pt.y);
                    if (dist <= bestDist) {
                        bestDist = dist;
                        bestAnchor = { nodeId: item.id, side, x: pt.x, y: pt.y };
                    }
                }
            });

            if (bestAnchor) return bestAnchor;

            // 2. 노드 영역 내부에 포인터가 있을 때 가장 가까운 4모서리 중 하나로 스냅
            for (const item of this.store.elementsMap.values()) {
                if (item.type !== 'node' || item.id === excludeNodeId) continue;
                const nLeft = item.left;
                const nTop = item.top;
                const nRight = nLeft + item.width;
                const nBottom = nTop + item.height;

                if (gridX >= nLeft && gridX <= nRight && gridY >= nTop && gridY <= nBottom) {
                    let closest = null;
                    let closestDist = Infinity;
                    for (const side of ANCHOR_SIDES) {
                        const pt = this.store.getNodeAnchorPoint(item, side);
                        if (!pt) continue;
                        const dist = Math.hypot(gridX - pt.x, gridY - pt.y);
                        if (dist < closestDist) {
                            closestDist = dist;
                            closest = { nodeId: item.id, side, x: pt.x, y: pt.y };
                        }
                    }
                    if (closest) return closest;
                }
            }

            return null;
        }

        cancelEdgeConnect() {
            if (!this.edgeConnectData) return;
            const data = this.edgeConnectData;
            if (data.pointerId !== undefined) {
                try { document.body.releasePointerCapture(data.pointerId); } catch (_) { }
            }
            this.clearSnapHighlight();
            document.body.classList.remove('is-connecting-edge');
            if (data.sourceNode) data.sourceNode.classList.remove('is-edge-source');
            if (data.mode === 'create' && data.previewEl) {
                data.previewEl.remove();
            } else if (data.mode === 'reconnect' && data.edgeItem) {
                this.store.updateEdgeVisual(data.edgeItem);
            }
            if (this.historyManager) this.historyManager.discardActionStart();
            this.edgeConnectData = null;
        }

        cancelEdgeBend() {
            if (!this.edgeBendData) return;
            const data = this.edgeBendData;
            if (data.pointerId !== undefined) {
                try { document.body.releasePointerCapture(data.pointerId); } catch (_) { }
            }
            document.body.classList.remove('is-bending-edge');
            if (data.handleEl) data.handleEl.classList.remove('is-dragging');
            this.viewport.hideTooltip();
            data.edgeItem.bend1 = data.initialBend1;
            data.edgeItem.bend2 = data.initialBend2;
            this.store.updateEdgeVisual(data.edgeItem);
            if (this.historyManager) this.historyManager.discardActionStart();
            this.edgeBendData = null;
        }

        showContextMenu(clientX, clientY, targetMode = 'canvas', hasSelection = false) {
            if (!this.contextMenuEl) return;
            const gridPos = this.viewport.screenToGrid(clientX, clientY);
            this.contextMenuGridPos = gridPos;

            const canvasItems = document.getElementById('ctx-canvas-items');
            const objectItems = document.getElementById('ctx-object-items');
            const textItems = document.getElementById('ctx-text-items');
            const formatGroup = document.getElementById('ctx-text-format-group');

            if (canvasItems) canvasItems.style.display = 'none';
            if (objectItems) objectItems.style.display = 'none';
            if (textItems) textItems.style.display = 'none';

            if (targetMode === 'object') {
                if (objectItems) objectItems.style.display = 'block';
            } else if (targetMode === 'text') {
                if (textItems) {
                    textItems.style.display = 'block';
                    if (formatGroup) {
                        formatGroup.style.display = hasSelection ? 'block' : 'none';
                    }
                }
            } else {
                if (canvasItems) canvasItems.style.display = 'block';
            }

            let posX = clientX;
            let posY = clientY;

            this.contextMenuEl.style.left = `${posX}px`;
            this.contextMenuEl.style.top = `${posY}px`;
            this.contextMenuEl.classList.add('show');

            const menuRect = this.contextMenuEl.getBoundingClientRect();
            if (posX + menuRect.width > window.innerWidth - 10) {
                posX = Math.max(10, window.innerWidth - menuRect.width - 10);
            }
            if (posY + menuRect.height > window.innerHeight - 10) {
                posY = Math.max(10, window.innerHeight - menuRect.height - 10);
            }
            this.contextMenuEl.style.left = `${posX}px`;
            this.contextMenuEl.style.top = `${posY}px`;
        }

        hideContextMenu() {
            if (this.contextMenuEl) {
                this.contextMenuEl.classList.remove('show');
            }
        }

        bindEvents() {
            // 노드 더블클릭 -> 글쓰기(편집) 모드 진입 (수식 더블클릭 시 수식 수정 버블, 마커 더블클릭 시 기호 수정 버블 활성화)
            window.addEventListener('dblclick', (e) => {
                const bendHandle = e.target.closest('.edge-bend');
                if (bendHandle) {
                    const edgeEl = bendHandle.closest('.edge');
                    const edgeItem = edgeEl ? this.store.elementsMap.get(edgeEl.id) : null;
                    if (edgeItem && edgeItem.type === 'edge') {
                        e.preventDefault();
                        e.stopPropagation();
                        if (this.historyManager) this.historyManager.recordActionStart();
                        edgeItem.bend1 = null;
                        edgeItem.bend2 = null;
                        this.store.updateEdgeVisual(edgeItem);
                        if (this.historyManager) this.historyManager.commitAction();
                        return;
                    }
                }

                const node = e.target.closest('.node');
                if (node) {
                    e.preventDefault();
                    this.selectionManager.select(node);
                    this.textEditor.startEditing(node, e.clientX, e.clientY);

                    const clickedMath = e.target.closest('.inline-math');
                    if (clickedMath) {
                        this.textEditor.activateMathBubble(clickedMath, 'end');
                    }
                    const clickedGraph = e.target.closest('.inline-graph');
                    if (clickedGraph) {
                        this.textEditor.activateGraphBubble(clickedGraph, 'end');
                    }
                    const clickedMarker = e.target.closest('.bullet-marker');
                    if (clickedMarker) {
                        this.textEditor.activateMarkerBubble(clickedMarker);
                    }
                }
            });

            // 마우스 우클릭 -> 캔버스, 개체 및 텍스트 편집 컨텍스트 메뉴
            window.addEventListener('contextmenu', (e) => {
                if (e.target.closest('#canvas-context-menu, #math-mini-code-bubble, #graph-mini-code-bubble, #marker-mini-bubble, .modal-overlay')) {
                    e.preventDefault();
                    return;
                }

                // 텍스트 편집 중인 노드 내부에서 우클릭한 경우: 텍스트 컨텍스트 메뉴 (수식 추가, 서식)
                const editingNode = e.target.closest('.node.is-editing');
                if (editingNode) {
                    e.preventDefault();
                    const textEl = editingNode.querySelector('.node-text');
                    const sel = window.getSelection();
                    let hasSelection = false;

                    if (sel && sel.rangeCount > 0 && !sel.isCollapsed) {
                        const range = sel.getRangeAt(0);
                        if (editingNode.contains(range.commonAncestorContainer)) {
                            hasSelection = true;
                            this.textEditor.savedSelectionRange = range.cloneRange();
                        }
                    }

                    if (!hasSelection && textEl) {
                        this.textEditor.placeCaretAtPoint(textEl, e.clientX, e.clientY);
                        const curSel = window.getSelection();
                        if (curSel && curSel.rangeCount > 0) {
                            this.textEditor.savedSelectionRange = curSel.getRangeAt(0).cloneRange();
                        }
                    }

                    this.showContextMenu(e.clientX, e.clientY, 'text', hasSelection);
                    return;
                }

                e.preventDefault();

                const clickedObject = e.target.closest('.node, .edge');
                if (clickedObject) {
                    // 개체 위에서 우클릭한 경우: 이미 선택된 개체가 아니면 해당 개체만 단일 선택
                    const isAlreadySelected = this.selectionManager.selectedElements.has(clickedObject);
                    if (!isAlreadySelected) {
                        this.selectionManager.select(clickedObject, false);
                    }
                    // 이미 선택되어 있는 경우(단일 또는 다중)는 기존 선택 상태 유지
                    this.showContextMenu(e.clientX, e.clientY, 'object');
                } else {
                    // 빈 캔버스 위에서 우클릭한 경우 (노드 생성)
                    this.showContextMenu(e.clientX, e.clientY, 'canvas');
                }
            });

            // 컨텍스트 메뉴 클릭 동작 (노드 생성 / 선택 개체 삭제 / 서식 적용 / 수식 추가)
            if (this.contextMenuEl) {
                // 포인터 다운 및 마우스 다운 시 캔버스 제스처로 전파 방지 및 텍스트 선택 해제 방지
                this.contextMenuEl.addEventListener('pointerdown', (e) => {
                    e.stopPropagation();
                });
                this.contextMenuEl.addEventListener('mousedown', (e) => {
                    e.preventDefault();
                    e.stopPropagation();
                });

                let lastActionTime = 0;
                const handleAction = (e) => {
                    const now = Date.now();
                    if (now - lastActionTime < 150) return;
                    lastActionTime = now;

                    const item = e.target.closest('.menu-item');
                    if (!item) return;

                    e.stopPropagation();
                    e.preventDefault();

                    const action = item.dataset.action;

                    if (action === 'undo') {
                        if (this.textEditor && this.textEditor.activeNode) {
                            const textEl = this.textEditor.activeNode.querySelector('.node-text');
                            if (textEl) {
                                textEl.focus();
                                if (this.textEditor.savedSelectionRange) {
                                    const s = window.getSelection();
                                    s.removeAllRanges();
                                    s.addRange(this.textEditor.savedSelectionRange);
                                }
                            }
                            document.execCommand('undo');
                        } else {
                            if (this.historyManager) this.historyManager.undo();
                        }
                    } else if (action === 'redo') {
                        if (this.textEditor && this.textEditor.activeNode) {
                            const textEl = this.textEditor.activeNode.querySelector('.node-text');
                            if (textEl) {
                                textEl.focus();
                                if (this.textEditor.savedSelectionRange) {
                                    const s = window.getSelection();
                                    s.removeAllRanges();
                                    s.addRange(this.textEditor.savedSelectionRange);
                                }
                            }
                            document.execCommand('redo');
                        } else {
                            if (this.historyManager) this.historyManager.redo();
                        }
                    } else if (action === 'create-node') {
                        this.addModeManager.setMode('node');
                    } else if (action === 'delete-selected') {
                        this.selectionManager.deleteSelected(this.store, this.historyManager);
                    } else if (action === 'export-json') {
                        if (this.dataManager) this.dataManager.exportJsonFile();
                    } else if (action === 'cloud-settings') {
                        if (this.dataManager && this.dataManager.openCloudModal) {
                            this.dataManager.openCloudModal();
                        }
                    } else if (action === 'insert-math') {
                        this.textEditor.insertNewMathAtCaret();
                    } else if (action === 'insert-graph') {
                        this.textEditor.insertNewGraphAtCaret();
                    } else if (action === 'add-bullet') {
                        this.textEditor.insertBulletItem();
                    } else if (action === 'format-bold') {
                        this.textEditor.applyFormat('bold');
                    } else if (action === 'format-italic') {
                        this.textEditor.applyFormat('italic');
                    } else if (action === 'format-underline') {
                        this.textEditor.applyFormat('underline');
                    } else if (action === 'align-left') {
                        this.textEditor.applyAlignment('left');
                    } else if (action === 'align-center') {
                        this.textEditor.applyAlignment('center');
                    } else if (action === 'align-right') {
                        this.textEditor.applyAlignment('right');
                    } else if (action === 'indent') {
                        this.textEditor.applyIndent(1);
                    } else if (action === 'outdent') {
                        this.textEditor.applyIndent(-1);
                    } else if (action === 'margin-increase') {
                        this.textEditor.applyBottomMargin(0.25);
                    } else if (action === 'margin-decrease') {
                        this.textEditor.applyBottomMargin(-0.25);
                    }

                    this.hideContextMenu();
                };

                this.contextMenuEl.addEventListener('click', handleAction);
                this.contextMenuEl.addEventListener('pointerup', handleAction);
            }

            // 포인터 다운: 휠 패닝, 리사이즈, 개체 이동, 영역 선택(Marquee)
            document.addEventListener('pointerdown', (e) => {
                // 컨텍스트 메뉴, 모달, 상태 뱃지, 또는 생성 취소 버튼 클릭 시 캔버스 동작 일체 차단
                if (e.target.closest('#canvas-context-menu, #add-mode-cancel-btn, #cloud-settings-modal, #cloud-status-indicator')) {
                    return;
                }

                // 컨텍스트 메뉴 바깥 클릭 시 닫기
                if (this.contextMenuEl && this.contextMenuEl.classList.contains('show')) {
                    this.hideContextMenu();
                }

                // 1. 휠 버튼(스크롤 클릭, button === 1): 화면 어디서든 패닝 시작
                if (e.button === 1) {
                    e.preventDefault();
                    this.viewport.isPanning = true;
                    this.viewport.panStartX = e.clientX;
                    this.viewport.panStartY = e.clientY;
                    this.viewport.startPanX = this.viewport.panX;
                    this.viewport.startPanY = this.viewport.panY;
                    document.body.classList.add('is-panning');
                    try { document.body.setPointerCapture(e.pointerId); } catch (_) { }
                    return;
                }

                // 터치 이벤트 관리 및 2손가락 핀치 줌 / 패닝 감지
                if (e.pointerType === 'touch') {
                    this.activeTouches.set(e.pointerId, { clientX: e.clientX, clientY: e.clientY });
                    if (this.activeTouches.size === 2) {
                        if (this.longPressTimer) {
                            clearTimeout(this.longPressTimer);
                            this.longPressTimer = null;
                        }
                        if (this.drawInfo) {
                            if (this.drawInfo.element) this.drawInfo.element.remove();
                            this.drawInfo = null;
                            this.viewport.hideTooltip();
                        }
                        if (this.edgeConnectData) {
                            this.cancelEdgeConnect();
                        }
                        if (this.marqueeData) {
                            if (this.marqueeEl) this.marqueeEl.style.display = 'none';
                            this.marqueeData = null;
                        }
                        const data = this.getTouchMidpointAndDistance();
                        if (data) {
                            this.touchStartData = {
                                initialMidX: data.midX,
                                initialMidY: data.midY,
                                initialDist: data.distance,
                                initialPanX: this.viewport.panX,
                                initialPanY: this.viewport.panY,
                                initialScale: this.viewport.scale
                            };
                        }
                        return;
                    }
                }

                // 터치 롱프레스 감지 (터치 디바이스 우클릭 대안, 500ms 유지 시 햅틱 및 메뉴 호출)
                if (e.pointerType === 'touch' && e.button === 0) {
                    const targetObject = e.target.closest('.node, .edge');
                    this.touchStartPos = { x: e.clientX, y: e.clientY };
                    if (this.longPressTimer) clearTimeout(this.longPressTimer);
                    this.longPressTimer = setTimeout(() => {
                        this.longPressTimer = null;
                        try { navigator.vibrate?.(40); } catch (_) { }
                        if (this.marqueeData) {
                            if (this.marqueeEl) this.marqueeEl.style.display = 'none';
                            this.marqueeData = null;
                        }
                        if (targetObject) {
                            const isAlreadySelected = this.selectionManager.selectedElements.has(targetObject);
                            if (!isAlreadySelected) {
                                this.selectionManager.select(targetObject, false);
                            }
                            this.showContextMenu(this.touchStartPos.x, this.touchStartPos.y, 'object');
                        } else {
                            this.showContextMenu(this.touchStartPos.x, this.touchStartPos.y, 'canvas');
                        }
                    }, 500);
                }

                // 글머리 기호 버블 바깥 클릭 시 기호 변경 확정 및 버블 닫기
                if (this.textEditor.activeMarkerTarget && !e.target.closest('#marker-mini-bubble, .bullet-marker')) {
                    this.textEditor.deactivateMarkerBubble(true);
                }

                // 수식 버블 바깥 클릭 시 수식 확정 및 버블 닫기
                if (this.textEditor.activeMathTarget && !e.target.closest('#math-mini-code-bubble, .inline-math')) {
                    this.textEditor.deactivateMathBubble(true, 'none');
                }

                // 그래프 버블 바깥 클릭 시 그래프 확정 및 버블 닫기
                if (this.textEditor.activeGraphTarget && !e.target.closest('#graph-mini-code-bubble, .inline-graph')) {
                    this.textEditor.deactivateGraphBubble(true, 'none');
                }

                // 편집 중인 노드 바깥 클릭 시 편집 모드 커밋 및 종료 (수식 버블, 그래프 버블, 기호 버블 또는 컨텍스트 메뉴 클릭 시 유지)
                if (this.textEditor.activeNode && !this.textEditor.activeNode.contains(e.target) && !e.target.closest('#math-mini-code-bubble, #graph-mini-code-bubble, #marker-mini-bubble, #canvas-context-menu')) {
                    this.textEditor.stopEditing(this.textEditor.activeNode);
                }

                // 상단 메뉴바 클릭 시 캔버스 동작 차단
                if (e.target.closest('#menu-bar')) return;

                // 텍스트 편집 중인 노드 내부 클릭 시: 커서 유지 및 빈 영역 클릭 시 포커스 보장
                const editingNode = e.target.closest('.node.is-editing');
                if (editingNode) {
                    const textEl = editingNode.querySelector('.node-text');
                    if (textEl && (!textEl.contains(e.target) || e.target === textEl)) {
                        // textEl 바깥의 노드 빈 공간 또는 textEl 내부의 빈 여백 클릭 시 포커스 유지 및 끝으로 커서 이동
                        e.preventDefault();
                        this.textEditor.placeCaretAtEnd(textEl);
                    }
                    return;
                }

                // 추가 모드 상태일 때: 마우스 좌클릭으로 노드 드래그 생성 시작
                if (this.addModeManager.currentMode && e.button === 0) {
                    if (e.target.closest('#add-mode-cancel-btn')) return;

                    const canvasX = (e.clientX - this.viewport.panX) / this.viewport.scale;
                    const canvasY = (e.clientY - this.viewport.panY) / this.viewport.scale;
                    const startCellX = Math.max(0, Math.floor(canvasX / this.viewport.cellSize));
                    const startCellY = Math.max(0, Math.floor(canvasY / this.viewport.cellSize));

                    this.viewport.ensureGridSize(startCellX + 1, startCellY + 1);

                    if (this.historyManager) this.historyManager.recordActionStart();

                    if (this.addModeManager.currentMode === 'node') {
                        const nodeDiv = this.store.createNodePreview(startCellX, startCellY);
                        this.drawInfo = {
                            type: 'node',
                            pointerId: e.pointerId,
                            startCellX,
                            startCellY,
                            element: nodeDiv
                        };
                        try { document.body.setPointerCapture(e.pointerId); } catch (_) { }
                        this.viewport.showTooltip(e.clientX + 14, e.clientY + 14, 'W: 1em, H: 1em', 0);
                        return;
                    }
                }

                // 2-A. 노드 4모서리 앵커 핸들 클릭 -> 새 Edge 연결 드래그 시작
                const anchorHandle = e.target.closest('.node-anchor');
                if (anchorHandle && e.button === 0) {
                    const node = anchorHandle.closest('.node');
                    const fromItem = node ? this.store.elementsMap.get(node.id) : null;
                    const fromSide = anchorHandle.dataset.side;
                    const startPt = this.store.getNodeAnchorPoint(fromItem, fromSide);
                    if (node && fromItem && startPt) {
                        e.stopPropagation();
                        e.preventDefault();

                        if (this.historyManager) this.historyManager.recordActionStart();

                        const previewEl = this.store.createEdgePreview(startPt, fromSide);
                        document.body.classList.add('is-connecting-edge');
                        node.classList.add('is-edge-source');

                        this.edgeConnectData = {
                            mode: 'create',
                            pointerId: e.pointerId,
                            fromNode: node.id,
                            fromSide,
                            startPt,
                            previewEl,
                            sourceNode: node,
                            snapTarget: null
                        };
                        try { document.body.setPointerCapture(e.pointerId); } catch (_) { }
                        return;
                    }
                }

                // 2-B. Edge 끝점 핸들 클릭 (단일 선택된 Edge) -> 다른 노드/변으로 재연결
                const edgePoint = e.target.closest('.edge-point');
                if (edgePoint && e.button === 0) {
                    const edgeEl = edgePoint.closest('.edge');
                    if (edgeEl && this.selectionManager.selectedElements.size === 1) {
                        const edgeItem = this.store.elementsMap.get(edgeEl.id);
                        if (edgeItem && edgeItem.type === 'edge') {
                            e.stopPropagation();
                            e.preventDefault();

                            const movingEnd = edgePoint.dataset.point; // 'start' | 'end'
                            const fixedNode = movingEnd === 'start' ? edgeItem.toNode : edgeItem.fromNode;
                            const fixedSide = movingEnd === 'start' ? edgeItem.toSide : edgeItem.fromSide;
                            const fixedItem = this.store.elementsMap.get(fixedNode);
                            const fixedPt = this.store.getNodeAnchorPoint(fixedItem, fixedSide);

                            if (fixedItem && fixedPt) {
                                if (this.historyManager) this.historyManager.recordActionStart();

                                document.body.classList.add('is-connecting-edge');
                                fixedItem.element.classList.add('is-edge-source');

                                this.edgeConnectData = {
                                    mode: 'reconnect',
                                    pointerId: e.pointerId,
                                    edgeItem,
                                    movingEnd,
                                    fixedNode,
                                    fixedSide,
                                    fixedPt,
                                    sourceNode: fixedItem.element,
                                    snapTarget: null
                                };
                                try { document.body.setPointerCapture(e.pointerId); } catch (_) { }
                                return;
                            }
                        }
                    }
                }

                // 2-B2. Edge 꺾임 제어점 핸들 클릭 (단일 선택된 Edge) -> 자유 1em 스냅 이동
                const bendHandle = e.target.closest('.edge-bend');
                if (bendHandle && e.button === 0) {
                    const edgeEl = bendHandle.closest('.edge');
                    if (edgeEl && this.selectionManager.selectedElements.size === 1) {
                        const edgeItem = this.store.elementsMap.get(edgeEl.id);
                        if (edgeItem && edgeItem.type === 'edge') {
                            e.stopPropagation();
                            e.preventDefault();

                            const ctrl = this.store.getEdgeControlPoints(edgeItem);
                            if (ctrl) {
                                if (this.historyManager) this.historyManager.recordActionStart();
                                const initialBend1 = edgeItem.bend1 ? { ...edgeItem.bend1 } : null;
                                const initialBend2 = edgeItem.bend2 ? { ...edgeItem.bend2 } : null;

                                if (!edgeItem.bend1) {
                                    edgeItem.bend1 = { dx: ctrl.c1.x - ctrl.p1.x, dy: ctrl.c1.y - ctrl.p1.y };
                                }
                                if (!edgeItem.bend2) {
                                    edgeItem.bend2 = { dx: ctrl.c2.x - ctrl.p2.x, dy: ctrl.c2.y - ctrl.p2.y };
                                }

                                document.body.classList.add('is-bending-edge');
                                bendHandle.classList.add('is-dragging');

                                this.edgeBendData = {
                                    pointerId: e.pointerId,
                                    edgeItem,
                                    bendIndex: parseInt(bendHandle.dataset.bend, 10),
                                    handleEl: bendHandle,
                                    initialBend1,
                                    initialBend2,
                                    isDragging: false
                                };
                                try { document.body.setPointerCapture(e.pointerId); } catch (_) { }
                                return;
                            }
                        }
                    }
                }

                // 2-C. 노드 리사이즈 핸들 클릭 (단일 선택된 노드)
                const resizeHandle = e.target.closest('.node-resize');
                if (resizeHandle && e.button === 0) {
                    const node = resizeHandle.closest('.node');
                    if (node && this.selectionManager.selectedElements.size === 1) {
                        e.stopPropagation();
                        e.preventDefault();
                        const side = resizeHandle.dataset.resizeSide;

                        if (this.historyManager) this.historyManager.recordActionStart();

                        this.resizeData = {
                            type: 'node-resize',
                            node,
                            side,
                            startClientX: e.clientX,
                            startClientY: e.clientY,
                            startLeft: parseFloat(node.dataset.left) || 0,
                            startTop: parseFloat(node.dataset.top) || 0,
                            startWidth: parseFloat(node.dataset.width) || 1,
                            startHeight: parseFloat(node.dataset.height) || 1,
                            pointerId: e.pointerId,
                            isDragging: false
                        };
                        try { document.body.setPointerCapture(e.pointerId); } catch (_) { }
                        return;
                    }
                }

                // 3. 개체 (Node / Edge) 클릭: 선택 및 Node 다중 이동 드래그 준비
                const clickedObject = e.target.closest('.node, .edge');
                if (clickedObject && e.button === 0) {
                    const isAlreadySelected = this.selectionManager.selectedElements.has(clickedObject);

                    // 미선택 개체 클릭 시 선택 반영
                    if (!isAlreadySelected) {
                        if (e.shiftKey) {
                            this.selectionManager.select(clickedObject, true);
                        } else {
                            this.selectionManager.select(clickedObject, false);
                        }
                    }

                    // 이동 대상 Node 목록 및 음수 좌표 이동 제한 계산 (Edge는 노드에 종속되므로 직접 드래그 이동 제외)
                    let minAllowedDeltaX = -Infinity;
                    let minAllowedDeltaY = -Infinity;
                    const items = [];

                    this.selectionManager.selectedElements.forEach(el => {
                        if (!el.classList.contains('node')) return;
                        const left = parseFloat(el.dataset.left) || 0;
                        const top = parseFloat(el.dataset.top) || 0;
                        const width = parseFloat(el.dataset.width) || 0;
                        const height = parseFloat(el.dataset.height) || 0;

                        if (-left > minAllowedDeltaX) minAllowedDeltaX = -left;
                        if (-top > minAllowedDeltaY) minAllowedDeltaY = -top;

                        items.push({
                            el,
                            id: el.id,
                            type: 'node',
                            initialLeft: left,
                            initialTop: top,
                            width,
                            height
                        });
                    });

                    // Node 이동 시 연결된 Edge 목록 추적
                    const connectedEdges = [];
                    if (items.length > 0) {
                        const movingNodeIds = new Set(items.map(it => it.id));
                        this.store.elementsMap.forEach(item => {
                            if (item.type === 'edge' && (movingNodeIds.has(item.fromNode) || movingNodeIds.has(item.toNode))) {
                                connectedEdges.push(item);
                            }
                        });
                        if (this.historyManager) this.historyManager.recordActionStart();
                    }

                    this.moveData = {
                        pointerId: e.pointerId,
                        startClientX: e.clientX,
                        startClientY: e.clientY,
                        minDeltaX: minAllowedDeltaX,
                        minDeltaY: minAllowedDeltaY,
                        items,
                        connectedEdges,
                        isDragging: false,
                        clickedObject,
                        isAlreadySelected,
                        isShift: e.shiftKey
                    };

                    // 클릭만 할 경우(편집 진입) 방해하지 않도록 setPointerCapture는 pointermove에서 드래그 시작 시에만 설정
                    return;
                }

                // 4. 빈 배경 클릭 (e.button === 0): 영역 선택(Marquee) 준비
                if (!this.addModeManager.currentMode && e.button === 0) {
                    const gridPos = this.viewport.screenToGridFloat(e.clientX, e.clientY);
                    this.marqueeData = {
                        pointerId: e.pointerId,
                        startX: gridPos.x,
                        startY: gridPos.y,
                        startClientX: e.clientX,
                        startClientY: e.clientY,
                        isDragging: false,
                        isShift: e.shiftKey,
                        initialSelection: new Set(this.selectionManager.selectedElements)
                    };
                    try { document.body.setPointerCapture(e.pointerId); } catch (_) { }
                }
            });

            // 포인터 이동
            document.addEventListener('pointermove', (e) => {
                // 터치 2손가락 제스처(핀치 줌 / 2손가락 패닝)
                if (e.pointerType === 'touch') {
                    this.activeTouches.set(e.pointerId, { clientX: e.clientX, clientY: e.clientY });
                    if (this.activeTouches.size === 2 && this.touchStartData) {
                        const data = this.getTouchMidpointAndDistance();
                        if (data && this.touchStartData.initialDist > 0) {
                            const scaleRatio = data.distance / this.touchStartData.initialDist;
                            const rawScale = Math.min(CONFIG.MAX_SCALE, Math.max(CONFIG.MIN_SCALE, this.touchStartData.initialScale * scaleRatio));
                            const newScale = getClosestZoomStep(rawScale);

                            const gridMidX = (this.touchStartData.initialMidX - this.touchStartData.initialPanX) / this.touchStartData.initialScale;
                            const gridMidY = (this.touchStartData.initialMidY - this.touchStartData.initialPanY) / this.touchStartData.initialScale;

                            const targetPanX = data.midX - gridMidX * newScale;
                            const targetPanY = data.midY - gridMidY * newScale;

                            const clamped = this.viewport.clampPan(targetPanX, targetPanY, newScale);
                            this.viewport.scale = newScale;
                            this.viewport.panX = clamped.x;
                            this.viewport.panY = clamped.y;
                            this.viewport.applyTransform();

                            const tooltipX = data.midX - 25;
                            const tooltipY = data.midY > 60 ? data.midY - 45 : data.midY + 45;
                            this.viewport.showTooltip(tooltipX, tooltipY, `${Math.round(newScale * 200)}%`, 1000);
                        }
                        return;
                    }
                }

                // 터치 롱프레스 이동 시 취소
                if (this.longPressTimer) {
                    const dist = Math.hypot(e.clientX - this.touchStartPos.x, e.clientY - this.touchStartPos.y);
                    if (dist > 8) {
                        clearTimeout(this.longPressTimer);
                        this.longPressTimer = null;
                    }
                }

                // 0. 노드 드래그 생성 중
                if (this.drawInfo && this.drawInfo.pointerId === e.pointerId) {
                    const canvasX = (e.clientX - this.viewport.panX) / this.viewport.scale;
                    const canvasY = (e.clientY - this.viewport.panY) / this.viewport.scale;
                    const currCellX = Math.floor(canvasX / this.viewport.cellSize);
                    const currCellY = Math.floor(canvasY / this.viewport.cellSize);

                    if (this.drawInfo.type === 'node') {
                        const safeCurrX = Math.max(0, currCellX);
                        const safeCurrY = Math.max(0, currCellY);

                        const leftCell = Math.min(this.drawInfo.startCellX, safeCurrX);
                        const topCell = Math.min(this.drawInfo.startCellY, safeCurrY);
                        const widthCell = Math.max(1, Math.abs(safeCurrX - this.drawInfo.startCellX) + 1);
                        const heightCell = Math.max(1, Math.abs(safeCurrY - this.drawInfo.startCellY) + 1);

                        this.drawInfo.element.style.left = `${leftCell}em`;
                        this.drawInfo.element.style.top = `${topCell}em`;
                        this.drawInfo.element.style.width = `${widthCell}em`;
                        this.drawInfo.element.style.height = `${heightCell}em`;

                        this.drawInfo.element.dataset.left = leftCell;
                        this.drawInfo.element.dataset.top = topCell;
                        this.drawInfo.element.dataset.width = widthCell;
                        this.drawInfo.element.dataset.height = heightCell;

                        this.viewport.showTooltip(e.clientX + 14, e.clientY + 14, `W: ${widthCell}em, H: ${heightCell}em`, 0);
                        this.viewport.ensureGridSize(leftCell + widthCell, topCell + heightCell);
                        return;
                    }
                }

                // 0-B. 노드 8점 Edge 연결/재연결 드래그 중
                if (this.edgeConnectData && this.edgeConnectData.pointerId === e.pointerId) {
                    const gridPos = this.viewport.screenToGridFloat(e.clientX, e.clientY);
                    const excludeId = this.edgeConnectData.mode === 'create'
                        ? this.edgeConnectData.fromNode
                        : this.edgeConnectData.fixedNode;

                    const snap = this.findEdgeSnapTarget(gridPos.x, gridPos.y, excludeId);
                    this.edgeConnectData.snapTarget = snap;
                    this.updateSnapHighlight(snap);

                    const endPt = snap ? { x: snap.x, y: snap.y } : { x: gridPos.x, y: gridPos.y };
                    const endSide = snap ? snap.side : null;

                    if (this.edgeConnectData.mode === 'create') {
                        const { previewEl, startPt, fromSide } = this.edgeConnectData;
                        const pts = computeOrthogonalPath(startPt, fromSide, endPt, endSide);
                        this.store.applyEdgePathGeometry(previewEl, pts);
                    } else if (this.edgeConnectData.mode === 'reconnect') {
                        const { edgeItem, movingEnd, fixedPt, fixedSide } = this.edgeConnectData;
                        const pts = movingEnd === 'start'
                            ? computeOrthogonalPath(endPt, endSide, fixedPt, fixedSide)
                            : computeOrthogonalPath(fixedPt, fixedSide, endPt, endSide);
                        this.store.applyEdgePathGeometry(edgeItem.element, pts);
                    }
                    return;
                }

                // 0-C. Edge 꺾임 제어점 자유 드래그 중 (1em 그리드 스냅)
                if (this.edgeBendData && this.edgeBendData.pointerId === e.pointerId) {
                    const { edgeItem, bendIndex } = this.edgeBendData;
                    const raw = this.viewport.screenToGridFloat(e.clientX, e.clientY);
                    const gx = Math.max(0, Math.round(raw.x));
                    const gy = Math.max(0, Math.round(raw.y));
                    const ep = this.store.getEdgeEndpoints(edgeItem);
                    if (ep) {
                        if (bendIndex === 1) {
                            edgeItem.bend1 = { dx: gx - ep.x1, dy: gy - ep.y1 };
                        } else {
                            edgeItem.bend2 = { dx: gx - ep.x2, dy: gy - ep.y2 };
                        }
                        this.edgeBendData.isDragging = true;
                        this.store.updateEdgeVisual(edgeItem);
                        this.viewport.ensureGridSize(gx + 2, gy + 2);
                        this.viewport.showTooltip(e.clientX + 14, e.clientY + 14, `X: ${gx}em, Y: ${gy}em`, 0);
                    }
                    return;
                }

                // A. 휠 클릭 패닝 중
                if (this.viewport.isPanning) {
                    const dx = e.clientX - this.viewport.panStartX;
                    const dy = e.clientY - this.viewport.panStartY;
                    this.viewport.setPan(this.viewport.startPanX + dx, this.viewport.startPanY + dy);
                    return;
                }

                // B. 노드 리사이즈 드래그 중
                if (this.resizeData && this.resizeData.pointerId === e.pointerId) {
                    if (!this.resizeData.isDragging) {
                        if (Math.hypot(e.clientX - this.resizeData.startClientX, e.clientY - this.resizeData.startClientY) > 2) {
                            this.resizeData.isDragging = true;
                            if (this.resizeData.side === 'top' || this.resizeData.side === 'bottom') {
                                document.body.classList.add('is-resizing-ns');
                            } else {
                                document.body.classList.add('is-resizing-ew');
                            }
                        }
                    }

                    if (this.resizeData.isDragging) {
                        const dxPx = e.clientX - this.resizeData.startClientX;
                        const dyPx = e.clientY - this.resizeData.startClientY;

                        const deltaX = Math.round(dxPx / (this.viewport.scale * this.viewport.cellSize));
                        const deltaY = Math.round(dyPx / (this.viewport.scale * this.viewport.cellSize));

                        const { node, side, startLeft, startTop, startWidth, startHeight } = this.resizeData;
                        let newL = startLeft;
                        let newT = startTop;
                        let newW = startWidth;
                        let newH = startHeight;

                        if (side === 'right') {
                            newW = Math.max(1, startWidth + deltaX);
                        } else if (side === 'bottom') {
                            newH = Math.max(1, startHeight + deltaY);
                        } else if (side === 'left') {
                            newL = Math.max(0, Math.min(startLeft + startWidth - 1, startLeft + deltaX));
                            newW = startLeft + startWidth - newL;
                        } else if (side === 'top') {
                            newT = Math.max(0, Math.min(startTop + startHeight - 1, startTop + deltaY));
                            newH = startTop + startHeight - newT;
                        }

                        node.dataset.left = newL;
                        node.dataset.top = newT;
                        node.dataset.width = newW;
                        node.dataset.height = newH;

                        node.style.left = `${newL}em`;
                        node.style.top = `${newT}em`;
                        node.style.width = `${newW}em`;
                        node.style.height = `${newH}em`;

                        const item = this.store.elementsMap.get(node.id);
                        if (item) {
                            item.left = newL;
                            item.top = newT;
                            item.width = newW;
                            item.height = newH;
                        }

                        this.store.updateEdgesForNode(node.id);
                        this.viewport.showTooltip(e.clientX + 14, e.clientY + 14, `W: ${newW}em, H: ${newH}em`, 0);
                        this.viewport.ensureGridSize(newL + newW, newT + newH);
                        return;
                    }
                }

                // C. 선택된 Node 다중 이동 드래그 중
                if (this.moveData && this.moveData.pointerId === e.pointerId) {
                    if (this.moveData.items.length === 0) return;
                    if (!this.moveData.isDragging) {
                        if (Math.hypot(e.clientX - this.moveData.startClientX, e.clientY - this.moveData.startClientY) > 3) {
                            this.moveData.isDragging = true;
                            document.body.classList.add('is-moving-objects');
                            try { document.body.setPointerCapture(e.pointerId); } catch (_) { }
                        }
                    }

                    if (this.moveData.isDragging) {
                        const dxPx = e.clientX - this.moveData.startClientX;
                        const dyPx = e.clientY - this.moveData.startClientY;

                        const rawDeltaX = Math.round(dxPx / (this.viewport.scale * this.viewport.cellSize));
                        const rawDeltaY = Math.round(dyPx / (this.viewport.scale * this.viewport.cellSize));

                        const deltaX = Math.max(this.moveData.minDeltaX, rawDeltaX);
                        const deltaY = Math.max(this.moveData.minDeltaY, rawDeltaY);

                        let minOverallX = Infinity;
                        let minOverallY = Infinity;
                        let maxOverallRight = 0;
                        let maxOverallBottom = 0;

                        this.moveData.items.forEach(it => {
                            const newLeft = it.initialLeft + deltaX;
                            const newTop = it.initialTop + deltaY;

                            it.el.dataset.left = newLeft;
                            it.el.dataset.top = newTop;
                            it.el.style.left = `${newLeft}em`;
                            it.el.style.top = `${newTop}em`;

                            const item = this.store.elementsMap.get(it.id);
                            if (item) {
                                item.left = newLeft;
                                item.top = newTop;
                            }

                            if (newLeft < minOverallX) minOverallX = newLeft;
                            if (newTop < minOverallY) minOverallY = newTop;
                            const right = newLeft + it.width;
                            const bottom = newTop + it.height;
                            if (right > maxOverallRight) maxOverallRight = right;
                            if (bottom > maxOverallBottom) maxOverallBottom = bottom;
                        });

                        // Node 이동에 따라 연결된 Edge 위치 갱신
                        if (this.moveData.connectedEdges && this.moveData.connectedEdges.length > 0) {
                            this.moveData.connectedEdges.forEach(edgeItem => {
                                this.store.updateEdgeVisual(edgeItem);
                            });
                        }

                        if (minOverallX !== Infinity && minOverallY !== Infinity) {
                            this.viewport.showTooltip(e.clientX + 14, e.clientY + 14, `X: ${minOverallX}em, Y: ${minOverallY}em`, 0);
                        }

                        this.viewport.ensureGridSize(maxOverallRight, maxOverallBottom);
                        return;
                    }
                }

                // D. 영역 선택(Marquee) 사각형 드래그 중
                if (this.marqueeData && this.marqueeData.pointerId === e.pointerId) {
                    if (!this.marqueeData.isDragging) {
                        if (Math.hypot(e.clientX - this.marqueeData.startClientX, e.clientY - this.marqueeData.startClientY) > 4) {
                            this.marqueeData.isDragging = true;
                        }
                    }

                    if (this.marqueeData.isDragging && this.marqueeEl) {
                        const currPos = this.viewport.screenToGridFloat(e.clientX, e.clientY);
                        const mLeft = Math.min(this.marqueeData.startX, currPos.x);
                        const mRight = Math.max(this.marqueeData.startX, currPos.x);
                        const mTop = Math.min(this.marqueeData.startY, currPos.y);
                        const mBottom = Math.max(this.marqueeData.startY, currPos.y);

                        this.marqueeEl.style.left = `${mLeft}em`;
                        this.marqueeEl.style.top = `${mTop}em`;
                        this.marqueeEl.style.width = `${mRight - mLeft}em`;
                        this.marqueeEl.style.height = `${mBottom - mTop}em`;
                        this.marqueeEl.style.display = 'block';
                    }
                }
            });

            // 포인터 업: 동작 완료 처리
            const endAction = (e) => {
                // 0. 노드 드래그 생성 완료 처리
                if (this.drawInfo && this.drawInfo.pointerId === e.pointerId) {
                    try { document.body.releasePointerCapture(e.pointerId); } catch (_) { }
                    this.viewport.hideTooltip();

                    const createdElement = this.drawInfo.element;
                    const drawType = this.drawInfo.type;
                    this.drawInfo = null;

                    if (e.type === 'pointercancel') {
                        if (createdElement) createdElement.remove();
                        if (this.historyManager) this.historyManager.discardActionStart();
                        this.addModeManager.setMode(null);
                        return;
                    }

                    if (createdElement) {
                        if (drawType === 'node') {
                            const left = parseInt(createdElement.dataset.left) || 0;
                            const top = parseInt(createdElement.dataset.top) || 0;
                            const width = parseInt(createdElement.dataset.width) || 1;
                            const height = parseInt(createdElement.dataset.height) || 1;

                            this.store.registerNodeElement(createdElement, left, top, width, height, '');
                            this.selectionManager.select(createdElement);
                            if (this.historyManager) this.historyManager.commitAction();
                            this.textEditor.startEditing(createdElement);
                        }
                    } else {
                        if (this.historyManager) this.historyManager.discardActionStart();
                    }

                    this.addModeManager.setMode(null);
                    return;
                }

                // 0-B. 노드 4모서리 Edge 연결/재연결 완료 처리
                if (this.edgeConnectData && this.edgeConnectData.pointerId === e.pointerId) {
                    const data = this.edgeConnectData;
                    this.edgeConnectData = null;
                    try { document.body.releasePointerCapture(e.pointerId); } catch (_) { }
                    this.clearSnapHighlight();
                    document.body.classList.remove('is-connecting-edge');
                    if (data.sourceNode) data.sourceNode.classList.remove('is-edge-source');

                    if (data.mode === 'create') {
                        if (data.previewEl) data.previewEl.remove();
                        if (e.type !== 'pointercancel' && data.snapTarget &&
                            !this.store.hasDuplicateEdge(data.fromNode, data.fromSide, data.snapTarget.nodeId, data.snapTarget.side)) {
                            const createdEdge = this.store.createEdgeElement(
                                null,
                                data.fromNode,
                                data.fromSide,
                                data.snapTarget.nodeId,
                                data.snapTarget.side
                            );
                            this.selectionManager.select(createdEdge);
                            if (this.historyManager) this.historyManager.commitAction();
                        } else {
                            if (this.historyManager) this.historyManager.discardActionStart();
                        }
                    } else if (data.mode === 'reconnect') {
                        const { edgeItem, movingEnd, fixedNode, fixedSide, snapTarget } = data;
                        let committed = false;
                        if (e.type !== 'pointercancel' && snapTarget) {
                            const newFromNode = movingEnd === 'start' ? snapTarget.nodeId : fixedNode;
                            const newFromSide = movingEnd === 'start' ? snapTarget.side : fixedSide;
                            const newToNode = movingEnd === 'start' ? fixedNode : snapTarget.nodeId;
                            const newToSide = movingEnd === 'start' ? fixedSide : snapTarget.side;

                            if (newFromNode !== newToNode &&
                                !this.store.hasDuplicateEdge(newFromNode, newFromSide, newToNode, newToSide, edgeItem.id)) {
                                edgeItem.fromNode = newFromNode;
                                edgeItem.fromSide = newFromSide;
                                edgeItem.toNode = newToNode;
                                edgeItem.toSide = newToSide;
                                edgeItem.bend1 = null;
                                edgeItem.bend2 = null;
                                this.store.updateEdgeVisual(edgeItem);
                                if (this.historyManager) this.historyManager.commitAction();
                                committed = true;
                            }
                        }
                        if (!committed) {
                            this.store.updateEdgeVisual(edgeItem);
                            if (this.historyManager) this.historyManager.discardActionStart();
                        }
                    }
                    return;
                }

                // 0-C. Edge 꺾임 제어점 드래그 완료 처리
                if (this.edgeBendData && this.edgeBendData.pointerId === e.pointerId) {
                    const data = this.edgeBendData;
                    this.edgeBendData = null;
                    try { document.body.releasePointerCapture(e.pointerId); } catch (_) { }
                    document.body.classList.remove('is-bending-edge');
                    if (data.handleEl) data.handleEl.classList.remove('is-dragging');
                    this.viewport.hideTooltip();

                    if (e.type === 'pointercancel' || !data.isDragging) {
                        data.edgeItem.bend1 = data.initialBend1;
                        data.edgeItem.bend2 = data.initialBend2;
                        this.store.updateEdgeVisual(data.edgeItem);
                        if (this.historyManager) this.historyManager.discardActionStart();
                    } else {
                        if (this.historyManager) this.historyManager.commitAction();
                    }
                    return;
                }

                // A. 패닝 종료
                if (this.viewport.isPanning) {
                    this.viewport.isPanning = false;
                    document.body.classList.remove('is-panning');
                    try { document.body.releasePointerCapture(e.pointerId); } catch (_) { }
                    this.store.queueRenderVisibleNodes(50);
                }

                // B. 노드 리사이즈 종료
                if (this.resizeData && this.resizeData.pointerId === e.pointerId) {
                    try { document.body.releasePointerCapture(e.pointerId); } catch (_) { }
                    document.body.classList.remove('is-resizing-ns', 'is-resizing-ew');
                    this.viewport.hideTooltip();
                    if (this.resizeData.isDragging) {
                        if (this.historyManager) this.historyManager.commitAction();
                    } else {
                        if (this.historyManager) this.historyManager.discardActionStart();
                    }
                    this.resizeData = null;
                }

                // C. 개체 이동 종료
                if (this.moveData && this.moveData.pointerId === e.pointerId) {
                    if (this.moveData.isDragging) {
                        try { document.body.releasePointerCapture(e.pointerId); } catch (_) { }
                        document.body.classList.remove('is-moving-objects');
                        this.viewport.hideTooltip();
                        if (this.historyManager) this.historyManager.commitAction();
                    } else {
                        if (this.historyManager) this.historyManager.discardActionStart();
                        // 드래그하지 않고 단순 클릭한 경우의 처리
                        if (this.moveData.isShift && this.moveData.isAlreadySelected) {
                            this.selectionManager.select(this.moveData.clickedObject, true);
                        } else if (!this.moveData.isShift && this.selectionManager.selectedElements.size > 1) {
                            this.selectionManager.select(this.moveData.clickedObject, false);
                        } else if (!this.moveData.isShift && this.moveData.isAlreadySelected && this.moveData.clickedObject.classList.contains('node')) {
                            // 이미 선택된 상태의 노드를 단순 클릭 -> 텍스트 편집 모드 진입 및 클릭 위치에 커서 배치
                            this.textEditor.startEditing(this.moveData.clickedObject, e.clientX, e.clientY);
                        }
                    }

                    this.moveData = null;
                }

                // D. 영역 선택(Marquee) 종료 및 노드 접촉 개체 판정
                if (this.marqueeData && this.marqueeData.pointerId === e.pointerId) {
                    try { document.body.releasePointerCapture(e.pointerId); } catch (_) { }

                    if (this.marqueeData.isDragging) {
                        const currPos = this.viewport.screenToGridFloat(e.clientX, e.clientY);
                        const mLeft = Math.min(this.marqueeData.startX, currPos.x);
                        const mRight = Math.max(this.marqueeData.startX, currPos.x);
                        const mTop = Math.min(this.marqueeData.startY, currPos.y);
                        const mBottom = Math.max(this.marqueeData.startY, currPos.y);

                        // 드롭 영역과 접촉/교차하는 모든 개체 선택
                        const newSelection = new Set(this.marqueeData.isShift ? this.marqueeData.initialSelection : []);
                        this.store.elementsMap.forEach(item => {
                            if (item.type === 'node') {
                                if (isNodeItemIntersecting(item, mLeft, mTop, mRight, mBottom)) {
                                    newSelection.add(item.element);
                                }
                            } else if (item.type === 'edge') {
                                if (isEdgeItemIntersecting(item, this.store, mLeft, mTop, mRight, mBottom)) {
                                    newSelection.add(item.element);
                                }
                            }
                        });

                        this.selectionManager.setSelection(newSelection);
                        if (this.marqueeEl) this.marqueeEl.style.display = 'none';
                    } else {
                        // 드래그 없이 빈 공간 단순 클릭 -> 선택 해제 (Shift 미입력 시)
                        if (!this.marqueeData.isShift) {
                            this.selectionManager.clear();
                        }
                    }

                    this.marqueeData = null;
                }

                if (e.pointerType === 'touch') {
                    this.activeTouches.delete(e.pointerId);
                    if (this.activeTouches.size < 2) {
                        if (this.touchStartData) {
                            this.store.queueRenderVisibleNodes(50);
                        }
                        this.touchStartData = null;
                    }
                }

                if (this.longPressTimer) {
                    clearTimeout(this.longPressTimer);
                    this.longPressTimer = null;
                }
            };

            document.addEventListener('pointerup', endAction);
            document.addEventListener('pointercancel', endAction);

            // 마우스 휠 줌/스크롤 시 뷰포트 영역 내 미렌더링 노드 지연 렌더링
            window.addEventListener('wheel', () => {
                this.store.queueRenderVisibleNodes(120);
            }, { passive: true });

            // 단축키 핸들러
            window.addEventListener('keydown', (e) => {
                const isEditing = Boolean(this.textEditor.activeNode);

                if (isEditing) {
                    if (e.key === 'Escape') {
                        e.preventDefault();
                        e.stopPropagation();
                        this.textEditor.stopEditing();
                    }
                    return;
                }

                // 실행 취소 / 다시 실행 (Undo / Redo)
                if ((e.ctrlKey || e.metaKey) && !e.altKey) {
                    const key = e.key.toLowerCase();
                    if (key === 'z') {
                        e.preventDefault();
                        if (e.shiftKey) {
                            if (this.historyManager) this.historyManager.redo();
                        } else {
                            if (this.historyManager) this.historyManager.undo();
                        }
                        return;
                    } else if (key === 'y') {
                        e.preventDefault();
                        if (this.historyManager) this.historyManager.redo();
                        return;
                    }
                }

                // Ctrl+S: GitHub 연동 시 즉시 GitHub 커밋 저장, 미연동 시 data.json 파일 다운로드
                // Ctrl+O: data.json 파일 가져오기 (열기)
                if ((e.ctrlKey || e.metaKey) && !e.altKey) {
                    const key = e.key.toLowerCase();
                    if (key === 's') {
                        e.preventDefault();
                        if (this.dataManager) {
                            if (this.dataManager.getGitHubConfig()) {
                                if (this.dataManager.saveTimer) {
                                    clearTimeout(this.dataManager.saveTimer);
                                }
                                this.dataManager.executeSave();
                            } else {
                                this.dataManager.exportJsonFile();
                            }
                        }
                        return;
                    } else if (key === 'o') {
                        e.preventDefault();
                        if (this.dataManager) this.dataManager.importJsonFile();
                        return;
                    }
                }

                // Escape: 모달 닫기, 컨텍스트 메뉴 닫기 또는 선택 해제
                if (e.key === 'Escape') {
                    const modal = document.getElementById('cloud-settings-modal');
                    if (modal && modal.classList.contains('show')) {
                        modal.classList.remove('show');
                        return;
                    }
                    if (this.contextMenuEl && this.contextMenuEl.classList.contains('show')) {
                        this.hideContextMenu();
                        return;
                    }
                    if (this.edgeBendData) {
                        this.cancelEdgeBend();
                        return;
                    }
                    if (this.addModeManager.currentMode) {
                        this.addModeManager.setMode(null);
                    } else {
                        this.selectionManager.clear();
                    }
                    return;
                }

                // Enter: 선택된 단일 노드 글쓰기(편집) 모드 진입
                if (e.key === 'Enter') {
                    if (this.selectionManager.selectedElements.size === 1) {
                        const [selectedNode] = this.selectionManager.selectedElements;
                        if (selectedNode && selectedNode.classList.contains('node')) {
                            e.preventDefault();
                            this.textEditor.startEditing(selectedNode);
                        }
                    }
                    return;
                }

                // Delete: 선택된 모든 개체 삭제
                if (e.key === 'Delete') {
                    if (this.selectionManager.selectedElements.size > 0) {
                        e.preventDefault();
                        this.selectionManager.deleteSelected(this.store, this.historyManager);
                    }
                    return;
                }
            });

            // 상단 삭제 버튼 클릭
            const deleteBtn = document.getElementById('delete-btn');
            if (deleteBtn) {
                deleteBtn.addEventListener('click', (e) => {
                    e.stopPropagation();
                    this.selectionManager.deleteSelected(this.store, this.historyManager);
                });
            }
        }
    }

    // =========================================================================
    // 9. 데이터 관리자 (GitHub REST API & Local Data Manager)
    // =========================================================================
    // 9. 데이터 관리자 (GitHub REST API & data.json Data Manager)
    //    - GitHub REST API data.json 실시간 fetch 및 10초 주기 자동 커밋
    //    - data.json 직접 내보내기/가져오기 (Export/Import)
    // =========================================================================
    class DataManager {
        constructor(store, viewport) {
            this.store = store;
            this.viewport = viewport;
            this.saveTimer = null;
            this.isSaving = false;
            this.fileSha = null;
            this.lastSavedJson = null;
            this.isDirty = false;
        }

        clearIndexedDB() {
            try {
                if (window.indexedDB) {
                    indexedDB.deleteDatabase('note-app-db');
                    console.log('[DataManager] IndexedDB 로컬 캐시 삭제 완료');
                }
            } catch (e) {
                console.warn('[DataManager] IndexedDB 삭제 오류:', e);
            }
        }

        getGitHubConfig() {
            try {
                const localSaved = localStorage.getItem('note_github_config');
                if (localSaved) {
                    const parsed = JSON.parse(localSaved);
                    if (parsed && parsed.owner && parsed.repo && parsed.token) {
                        return parsed;
                    }
                }
            } catch (_) { }

            if (window.GITHUB_CONFIG && window.GITHUB_CONFIG.owner && window.GITHUB_CONFIG.repo && window.GITHUB_CONFIG.token) {
                return window.GITHUB_CONFIG;
            }

            return null;
        }

        utf8ToBase64(str) {
            return btoa(encodeURIComponent(str).replace(/%([0-9A-F]{2})/g, (_, p1) => String.fromCharCode('0x' + p1)));
        }

        base64ToUtf8(str) {
            const cleanStr = (str || '').replace(/\s+/g, '');
            return decodeURIComponent(Array.prototype.map.call(atob(cleanStr), c => '%' + ('00' + c.charCodeAt(0).toString(16)).slice(-2)).join(''));
        }

        updateCloudStatus(state, text) {
            const badge = document.getElementById('cloud-status-indicator');
            if (!badge) return;
            const dot = badge.querySelector('.status-dot');
            const label = badge.querySelector('.status-text');

            if (dot) {
                dot.className = `status-dot ${state}`;
            }
            if (label) {
                label.textContent = text;
            }
            badge.title = `동기화 상태: ${text} (클릭하여 GitHub 설정)`;
        }

        getSerializedData() {
            const data = {
                nodes: [],
                edges: []
            };

            const nodes = [];
            const edges = [];

            this.store.elementsMap.forEach(item => {
                if (item.type === 'node') nodes.push(item);
                else if (item.type === 'edge') edges.push(item);
            });

            // 위쪽 -> 왼쪽 순서로 정렬하여 일관성 유지
            nodes.sort((a, b) => (a.top - b.top) || (a.left - b.left));
            edges.sort((a, b) => a.id.localeCompare(b.id));

            nodes.forEach(node => {
                data.nodes.push({
                    id: node.id,
                    type: 'text',
                    x: node.left,
                    y: node.top,
                    width: node.width,
                    height: node.height,
                    text: node.text || ''
                });
            });

            edges.forEach(edge => {
                const edgeObj = {
                    id: edge.id,
                    fromNode: edge.fromNode,
                    fromSide: edge.fromSide,
                    toNode: edge.toNode,
                    toSide: edge.toSide
                };
                if (edge.bend1) edgeObj.bend1 = { dx: edge.bend1.dx, dy: edge.bend1.dy };
                if (edge.bend2) edgeObj.bend2 = { dx: edge.bend2.dx, dy: edge.bend2.dy };
                data.edges.push(edgeObj);
            });

            return data;
        }

        renderData(data) {
            if (!data) return;

            // 기존 캔버스 요소 정리
            const existingIds = Array.from(this.store.elementsMap.keys());
            existingIds.forEach(id => this.store.removeElement(id));

            // 새 포맷(nodes) 우선, 구 포맷(objects) 폴백 지원
            const rawNodes = Array.isArray(data.nodes)
                ? data.nodes
                : (Array.isArray(data.objects) ? data.objects : []);

            rawNodes.forEach(node => {
                if (node.text === undefined && node.contents === undefined) return;
                const x = parseInt(node.x ?? node.left) || 0;
                const y = parseInt(node.y ?? node.top) || 0;
                const width = parseInt(node.width) || CONFIG.DEFAULT_NODE_WIDTH_EM;
                const height = parseInt(node.height) || CONFIG.DEFAULT_NODE_HEIGHT_EM;
                const text = (node.text ?? node.contents ?? '').replace(/&nbsp;/g, ' ').replace(/\u00a0/g, ' ');
                this.store.createNodeElement(node.id, x, y, width, height, text, true);
            });

            const rawEdges = Array.isArray(data.edges) ? data.edges : [];
            rawEdges.forEach(edge => {
                const fromItem = this.store.elementsMap.get(edge.fromNode);
                const toItem = this.store.elementsMap.get(edge.toNode);
                const fromSide = normalizeEdgeSide(edge.fromSide);
                const toSide = normalizeEdgeSide(edge.toSide);
                if (fromItem && fromItem.type === 'node' &&
                    toItem && toItem.type === 'node' &&
                    fromSide && toSide) {
                    this.store.createEdgeElement(edge.id, edge.fromNode, fromSide, edge.toNode, toSide, edge.bend1 || null, edge.bend2 || null);
                }
            });

            // 현재 화면 중심 영역에 있는 노드들 우선 렌더링
            this.store.renderVisibleNodes();

            // 초기 로드 시점의 데이터 스냅샷 저장 및 dirty 플래그 초기화
            this.lastSavedJson = JSON.stringify(this.getSerializedData());
            this.isDirty = false;
        }

        async fetchDefaultData() {
            try {
                const resp = await fetch(`data.json?_t=${Date.now()}`);
                if (resp.ok) {
                    return await resp.json();
                }
            } catch (err) {
                console.log('[DataManager] data.json fetch 불가 (로컬 오프라인 등):', err.message);
            }
            return { nodes: [], edges: [] };
        }

        async loadInitialData() {
            // 브라우저에 남아있던 이전 IndexedDB 캐시 완전히 제거
            this.clearIndexedDB();

            const config = this.getGitHubConfig();

            if (config) {
                try {
                    this.updateCloudStatus('syncing', 'GitHub 데이터 로드 중...');
                    const path = encodeURIComponent(config.path || 'data.json').replace(/%2F/g, '/');
                    const branch = config.branch || 'main';
                    const apiUrl = `https://api.github.com/repos/${config.owner}/${config.repo}/contents/${path}?ref=${branch}&_t=${Date.now()}`;

                    const res = await fetch(apiUrl, {
                        headers: {
                            'Authorization': `Bearer ${config.token}`,
                            'Accept': 'application/vnd.github.v3+json'
                        }
                    });

                    if (res.ok) {
                        const fileInfo = await res.json();
                        this.fileSha = fileInfo.sha;
                        if (fileInfo.content) {
                            const jsonText = this.base64ToUtf8(fileInfo.content);
                            const parsedData = JSON.parse(jsonText);
                            this.renderData(parsedData);
                            this.updateCloudStatus('synced', 'GitHub 동기화됨');
                            console.log('[DataManager] GitHub data.json 로드 완료, SHA:', this.fileSha);
                            return;
                        }
                    } else if (res.status === 404) {
                        console.log('[DataManager] GitHub 저장소에 data.json 없음 (404), 기본 data.json 로드');
                    } else {
                        throw new Error(`GitHub API 오류 (${res.status} ${res.statusText})`);
                    }
                } catch (err) {
                    console.warn('[DataManager] GitHub 데이터 로드 실패, 기본 data.json 로드:', err.message);
                    this.updateCloudStatus('error', 'GitHub 연결 실패');
                }
            }

            // GitHub 미연동 또는 실패 시 기본 data.json 로드
            const defaultData = (await this.fetchDefaultData()) || { nodes: [], edges: [] };
            this.renderData(defaultData);
            this.updateCloudStatus('offline', '로컬 모드 (GitHub 미연동)');
        }

        queueAutoSave(delay = 10000) {
            if (this.saveTimer) clearTimeout(this.saveTimer);
            this.isDirty = true;

            const config = this.getGitHubConfig();
            if (config) {
                this.updateCloudStatus('syncing', `${Math.round(delay / 1000)}초 후 GitHub 저장...`);
                this.saveTimer = setTimeout(async () => {
                    await this.executeSave();
                }, delay);
            } else {
                this.updateCloudStatus('offline', '로컬 모드 (GitHub 미연동)');
            }
        }

        async executeSave() {
            if (this.isSaving) return;

            // 저장 직전 다시 한번 변경사항 검증
            const currentData = this.getSerializedData();
            const currentJson = JSON.stringify(currentData);
            if (this.lastSavedJson && this.lastSavedJson === currentJson) {
                this.isDirty = false;
                this.updateCloudStatus('synced', 'GitHub 동기화됨');
                return;
            }

            this.isSaving = true;

            try {
                const config = this.getGitHubConfig();
                if (!config) {
                    this.updateCloudStatus('offline', '로컬 모드 (GitHub 미연동)');
                    return;
                }

                this.updateCloudStatus('syncing', 'GitHub에 저장 중...');

                const path = encodeURIComponent(config.path || 'data.json').replace(/%2F/g, '/');
                const branch = config.branch || 'main';
                const apiUrl = `https://api.github.com/repos/${config.owner}/${config.repo}/contents/${path}`;

                // SHA가 없으면 커밋 전에 현재 원격 파일의 SHA를 조회하여 충돌 방지
                if (!this.fileSha) {
                    try {
                        const checkRes = await fetch(`${apiUrl}?ref=${branch}&_t=${Date.now()}`, {
                            headers: {
                                'Authorization': `Bearer ${config.token}`,
                                'Accept': 'application/vnd.github.v3+json'
                            }
                        });
                        if (checkRes.ok) {
                            const fileInfo = await checkRes.json();
                            this.fileSha = fileInfo.sha;
                        }
                    } catch (_) { }
                }

                const jsonStr = JSON.stringify(currentData, null, 2);
                const base64Content = this.utf8ToBase64(jsonStr);

                const payload = {
                    message: `Auto-save note data [${new Date().toLocaleTimeString('ko-KR')}]`,
                    content: base64Content,
                    branch: branch
                };
                if (this.fileSha) {
                    payload.sha = this.fileSha;
                }

                const putRes = await fetch(apiUrl, {
                    method: 'PUT',
                    headers: {
                        'Authorization': `Bearer ${config.token}`,
                        'Accept': 'application/vnd.github.v3+json',
                        'Content-Type': 'application/json'
                    },
                    body: JSON.stringify(payload)
                });

                if (putRes.ok) {
                    const resJson = await putRes.json();
                    this.fileSha = resJson.content?.sha || resJson.commit?.sha || this.fileSha;
                    this.lastSavedJson = currentJson;
                    this.isDirty = false;
                    const now = new Date();
                    const timeStr = `${String(now.getHours()).padStart(2, '0')}:${String(now.getMinutes()).padStart(2, '0')}:${String(now.getSeconds()).padStart(2, '0')}`;
                    this.updateCloudStatus('synced', `GitHub 저장됨 (${timeStr})`);
                    console.log('[DataManager] GitHub REST API 자동 커밋 완료 (10초 주기), SHA:', this.fileSha);
                } else {
                    const errData = await putRes.json().catch(() => ({}));
                    if (putRes.status === 409) {
                        this.fileSha = null; // 다음 시도 시 최신 SHA 재조회
                    }
                    throw new Error(errData.message || `HTTP ${putRes.status}`);
                }
            } catch (err) {
                console.error('[DataManager] GitHub 자동 저장 실패:', err);
                this.updateCloudStatus('error', `저장 오류 (${err.message})`);
            } finally {
                this.isSaving = false;
            }
        }

        exportJsonFile() {
            const data = this.getSerializedData();
            const jsonStr = JSON.stringify(data, null, 2);
            const blob = new Blob([jsonStr], { type: 'application/json' });
            const url = URL.createObjectURL(blob);
            const a = document.createElement('a');
            a.href = url;
            a.download = 'data.json';
            document.body.appendChild(a);
            a.click();
            document.body.removeChild(a);
            URL.revokeObjectURL(url);
        }

        importJsonFile() {
            const fileInput = document.getElementById('file-input');
            if (fileInput) fileInput.click();
        }

        bindFileInput() {
            const fileInput = document.getElementById('file-input');
            if (fileInput) {
                fileInput.addEventListener('change', (e) => {
                    const file = e.target.files?.[0];
                    if (!file) return;
                    const reader = new FileReader();
                    reader.onload = async (evt) => {
                        try {
                            const data = JSON.parse(evt.target.result);
                            this.renderData(data);
                            this.queueAutoSave(100);
                            console.log('[DataManager] JSON 파일 불러오기 성공');
                        } catch (err) {
                            alert('올바른 JSON 형식이 아닙니다: ' + err.message);
                        }
                    };
                    reader.readAsText(file);
                    fileInput.value = ''; // 재선택 가능하도록 초기화
                });
            }
        }

        bindCloudModal() {
            const badge = document.getElementById('cloud-status-indicator');
            const modal = document.getElementById('cloud-settings-modal');
            const closeBtn = document.getElementById('modal-close-btn');
            const cancelBtn = document.getElementById('modal-cancel-btn');
            const saveBtn = document.getElementById('modal-save-btn');
            const resetBtn = document.getElementById('modal-reset-btn');
            const repoInput = document.getElementById('github-repo-input');
            const pathInput = document.getElementById('github-path-input');
            const branchInput = document.getElementById('github-branch-input');
            const tokenInput = document.getElementById('github-token-input');
            const statusMsg = document.getElementById('modal-status-msg');

            const openModal = () => {
                if (!modal) return;
                const currentConfig = this.getGitHubConfig();
                if (currentConfig) {
                    if (repoInput) repoInput.value = (currentConfig.owner && currentConfig.repo) ? `${currentConfig.owner}/${currentConfig.repo}` : '';
                    if (pathInput) pathInput.value = currentConfig.path || 'data.json';
                    if (branchInput) branchInput.value = currentConfig.branch || 'main';
                    if (tokenInput) tokenInput.value = currentConfig.token || '';
                }
                if (statusMsg) {
                    statusMsg.textContent = '';
                    statusMsg.className = 'modal-status-msg';
                }
                modal.classList.add('show');
            };

            const closeModal = () => {
                if (modal) modal.classList.remove('show');
            };

            if (badge) badge.addEventListener('click', openModal);
            if (closeBtn) closeBtn.addEventListener('click', closeModal);
            if (cancelBtn) cancelBtn.addEventListener('click', closeModal);
            if (modal) {
                modal.addEventListener('click', (e) => {
                    if (e.target === modal) closeModal();
                });
            }

            if (resetBtn) {
                resetBtn.addEventListener('click', () => {
                    if (confirm('GitHub 연동 설정을 초기화하고 로컬 모드로 전환하시겠습니까?')) {
                        localStorage.removeItem('note_github_config');
                        if (repoInput) repoInput.value = '';
                        if (tokenInput) tokenInput.value = '';
                        this.fileSha = null;
                        this.updateCloudStatus('offline', '로컬 모드 (GitHub 미연동)');
                        if (statusMsg) {
                            statusMsg.textContent = '연동 설정이 초기화되었습니다.';
                            statusMsg.className = 'modal-status-msg success';
                        }
                    }
                });
            }

            if (saveBtn) {
                saveBtn.addEventListener('click', async () => {
                    const rawRepo = (repoInput?.value || '').trim();
                    const path = (pathInput?.value || 'data.json').trim();
                    const branch = (branchInput?.value || 'main').trim();
                    const token = (tokenInput?.value || '').trim();

                    if (!rawRepo || !token) {
                        if (statusMsg) {
                            statusMsg.textContent = '저장소(owner/repo)와 GitHub Token을 모두 입력해 주세요.';
                            statusMsg.className = 'modal-status-msg error';
                        }
                        return;
                    }

                    const parts = rawRepo.split('/').map(s => s.trim()).filter(Boolean);
                    if (parts.length < 2) {
                        if (statusMsg) {
                            statusMsg.textContent = "저장소 형식을 '아이디/저장소이름' 형식으로 입력해 주세요. (예: octocat/my-notes)";
                            statusMsg.className = 'modal-status-msg error';
                        }
                        return;
                    }

                    const owner = parts[0];
                    const repo = parts[1];

                    if (statusMsg) {
                        statusMsg.textContent = 'GitHub 저장소 연결 테스트 중...';
                        statusMsg.className = 'modal-status-msg';
                    }

                    try {
                        // 저장소 접근 권한 테스트
                        const testUrl = `https://api.github.com/repos/${owner}/${repo}`;
                        const testRes = await fetch(testUrl, {
                            headers: {
                                'Authorization': `Bearer ${token}`,
                                'Accept': 'application/vnd.github.v3+json'
                            }
                        });

                        if (!testRes.ok) {
                            if (testRes.status === 401) throw new Error('유효하지 않은 Token(토큰)입니다.');
                            if (testRes.status === 404) throw new Error('저장소를 찾을 수 없습니다. 아이디와 저장소명을 확인하세요.');
                            throw new Error(`GitHub 오류 (${testRes.status})`);
                        }

                        const newConfig = { owner, repo, path, branch, token };
                        localStorage.setItem('note_github_config', JSON.stringify(newConfig));
                        this.fileSha = null;

                        if (statusMsg) {
                            statusMsg.textContent = 'GitHub 연결 성공! 최신 data.json을 불러오는 중...';
                            statusMsg.className = 'modal-status-msg success';
                        }

                        await this.loadInitialData();

                        setTimeout(closeModal, 800);
                    } catch (err) {
                        if (statusMsg) {
                            statusMsg.textContent = '연결 실패: ' + err.message;
                            statusMsg.className = 'modal-status-msg error';
                        }
                    }
                });
            }

            this.openCloudModal = openModal;
        }
    }

    // =========================================================================
    // 10. 애플리케이션 진입점 (Application Entry Point)
    // =========================================================================
    document.addEventListener('DOMContentLoaded', () => {
        const gridEl = document.getElementById('grid');
        const tooltipEl = document.getElementById('tooltip');

        if (!gridEl) {
            console.error('[NoteApp] #grid element not found!');
            return;
        }

        // 1. 뷰포트 & 그리드
        const viewport = new ViewportManager(gridEl, tooltipEl);

        // 2. 요소 저장소 (Node / Edge)
        const store = new ElementStore(gridEl, viewport);

        // 3. 선택 관리자
        const selectionManager = new SelectionManager();

        // 4. 데이터 관리자 (GitHub REST API & data.json)
        const dataManager = new DataManager(store, viewport);

        // 5. 실행 취소 / 다시 실행 관리자 (History Manager)
        const historyManager = new HistoryManager(store, viewport, selectionManager, dataManager);
        selectionManager.historyManager = historyManager;

        // 6. 텍스트 편집 관리자
        const textEditor = new TextEditorManager(store, selectionManager, historyManager);
        store.textEditor = textEditor;

        // 7. 생성 모드 관리자 (Node / Edge 추가)
        const addModeManager = new AddModeManager(store, selectionManager, textEditor);

        // 8. 인터랙션 & 변형 관리자
        const interaction = new InteractionManager(viewport, store, selectionManager, textEditor, addModeManager, historyManager, dataManager);
        addModeManager.interactionManager = interaction;

        // 9. 초기 데이터 로드 및 이벤트 바인딩
        dataManager.loadInitialData();
        dataManager.bindFileInput();
        dataManager.bindCloudModal();

        // 전역 접근용 네임스페이스 등록
        window.NoteApp = {
            viewport,
            store,
            selectionManager,
            historyManager,
            textEditor,
            addModeManager,
            interaction,
            dataManager,
            config: CONFIG
        };

        console.log('[NoteApp] Note Initialized Successfully - GitHub REST API Sync & 10s Auto-save Enabled');
    });

})();
