#!/usr/bin/env python3
"""Pure parsers for compiled Lean Layer-2 Norm expression literals.

Extracted verbatim from scripts/defect_scanner.py so the string parsing rules can
be unit-tested and reused without loading the full scanner.
"""

from __future__ import annotations

from dataclasses import dataclass
import re


@dataclass(frozen=True)
class CompiledNorm:
    kind: str
    who: str
    what: str
    cond: tuple[str, ...]
    exc: tuple[str, ...]
    when: str
    amt: str
    scope: str
    quote: str



_NORM_HEAD_RE = re.compile(r"\s*(?:,\s*)?⟨\.([a-z]+),\s*")
_LEAN_STR_RE = re.compile(r'"((?:[^"\\]|\\.)*)"\s*')
_COMMA_RE = re.compile(r",\s*")
_ESC_RE = re.compile(r'\\(["\\nrt]|x[0-9a-fA-F]{2})')
_ESC_MAP = {'"': '"', "\\": "\\", "n": "\n", "r": "\r", "t": "\t"}


def _unescape_lean_str(raw: str) -> str:
    if "\\" not in raw:
        return raw
    return _ESC_RE.sub(
        lambda m: _ESC_MAP[m.group(1)] if m.group(1) in _ESC_MAP else chr(int(m.group(1)[1:], 16)),
        raw,
    )


def _read_lean_str(buf: str, pos: int, label: str) -> tuple[str, int]:
    n = len(buf)
    if pos < n and buf[pos] == '"':
        end_q = buf.find('"', pos + 1)
        if end_q != -1 and "\\" not in buf[pos + 1 : end_q]:
            val = buf[pos + 1 : end_q]
            nxt = end_q + 1
            while nxt < n and buf[nxt].isspace():
                nxt += 1
            return val, nxt
    ms = _LEAN_STR_RE.match(buf, pos)
    if ms is None:
        raise ValueError(f"Missing {label} at offset {pos}")
    return _unescape_lean_str(ms.group(1)), ms.end()


def _skip_comma(buf: str, pos: int, label: str) -> int:
    n = len(buf)
    if pos < n and buf[pos] == ",":
        nxt = pos + 1
        while nxt < n and buf[nxt] == " ":
            nxt += 1
        if nxt == n or not buf[nxt].isspace():
            return nxt
    mc = _COMMA_RE.match(buf, pos)
    if mc is None:
        raise ValueError(f"Missing comma after {label} at offset {pos}")
    return mc.end()


def _parse_lean_str_list(buf: str, pos: int) -> tuple[tuple[str, ...], int]:
    n = len(buf)
    if pos >= n or buf[pos] != "[":
        raise ValueError(f"Expected '[' at offset {pos}")
    if pos + 1 < n and buf[pos + 1] == "]":
        return (), pos + 2
    pos += 1
    out: list[str] = []
    while pos < n:
        while pos < n and (buf[pos] == "," or buf[pos].isspace()):
            pos += 1
        if pos == n:
            break
        if buf[pos] == "]":
            return tuple(out), pos + 1
        if buf[pos] == '"':
            end_q = buf.find('"', pos + 1)
            if end_q != -1 and "\\" not in buf[pos + 1 : end_q]:
                out.append(buf[pos + 1 : end_q])
                pos = end_q + 1
                continue
        m = _LEAN_STR_RE.match(buf, pos)
        if m is None:
            raise ValueError(f"Malformed Lean string list at offset {pos}: {buf[pos:pos + 40]!r}")
        out.append(_unescape_lean_str(m.group(1)))
        pos = m.end()
    raise ValueError("Unclosed Lean string list '['")


def _skip_lean_bracket_list(buf: str, pos: int) -> int:
    n = len(buf)
    if pos >= n or buf[pos] != "[":
        raise ValueError(f"Expected '[' for refs list at offset {pos}")
    if pos + 1 < n and buf[pos + 1] == "]":
        return pos + 2
    depth = 0
    in_str = False
    esc = False
    for idx in range(pos, n):
        ch = buf[idx]
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                return idx + 1
    raise ValueError("Unclosed refs list '['")


def parse_compiled_norms_expr(buf: str) -> list[CompiledNorm]:
    """Parse the `[⟨.kind, ...⟩, ...]` list inside a `CnLawNational/N` `Item` definition."""
    pos = 0
    n = len(buf)
    rules: list[CompiledNorm] = []
    while pos < n:
        mh = _NORM_HEAD_RE.match(buf, pos)
        if mh is None:
            if not buf[pos:].strip():
                break
            raise ValueError(f"Malformed Norm constructor at offset {pos}: {buf[pos:pos + 50]!r}")
        kind = mh.group(1)
        pos = mh.end()

        who, pos = _read_lean_str(buf, pos, "Norm.who")
        pos = _skip_comma(buf, pos, "Norm.who")

        what, pos = _read_lean_str(buf, pos, "Norm.what")
        pos = _skip_comma(buf, pos, "Norm.what")

        cond, pos = _parse_lean_str_list(buf, pos)
        pos = _skip_comma(buf, pos, "Norm.cond")

        exc, pos = _parse_lean_str_list(buf, pos)
        pos = _skip_comma(buf, pos, "Norm.exc")

        when, pos = _read_lean_str(buf, pos, "Norm.when")
        pos = _skip_comma(buf, pos, "Norm.when")

        amt, pos = _read_lean_str(buf, pos, "Norm.amt")
        pos = _skip_comma(buf, pos, "Norm.amt")

        scope, pos = _read_lean_str(buf, pos, "Norm.scope")
        pos = _skip_comma(buf, pos, "Norm.scope")

        pos = _skip_lean_bracket_list(buf, pos)
        pos = _skip_comma(buf, pos, "Norm.refs")

        quote, pos = _read_lean_str(buf, pos, "Norm.quote")
        if pos >= n or buf[pos] != "⟩":
            raise ValueError(f"Missing closing '⟩' for Norm at offset {pos}")
        pos += 1

        rules.append(
            CompiledNorm(
                kind=kind,
                who=who,
                what=what,
                cond=cond,
                exc=exc,
                when=when,
                amt=amt,
                scope=scope,
                quote=quote,
            )
        )
    return rules

