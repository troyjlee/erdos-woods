"""The two local changes to the Project 11 level estimates for the sharp build.

Apply to bytes read from the pinned source before writing to a separate tree.
Never modify the external checkout. The line numbers address the original
obfuscated release, with a hash check for each affected module.
"""

from hashlib import sha256

# Each edit is (line, old, new). All five modules are recompiled from source.
# M14276 weakens the scale on the comparison between the two local models.
# M20073 checks this for the old levels. M88351 consumes the new allowance.
# M97351 retains the small-weight height error through the final addition.
# M70656 specializes the old stronger height estimate to this weaker interface.
CHANGES = {
    "M14276": ("4f2624ea2c113ecdd789a4d38fd5b677b8411a71642199508e64a8834f3de886", [
        (73, "K.w717789 60", "K.w717789 54"),
    ]),
    "M20073": ("e522f5a1ddb9b7d02dcf34b8e864838744b215b9a82b16792f21885347ccc1f9", [
        (136, "^ 60", "^ 54"),
        (142, "^ 63", "^ 57"),
        (146, "^ 60", "^ 54"),
        (148, "^ 60", "^ 54"),
        (148, "^ 63", "^ 57"),
    ]),
    "M88351": ("f31adf03efb84246e537ef8478bf5c70f7f5c1898956cb73906bf3d1946afd26", [
        (168, "K.w717789 60", "K.w717789 54"),
        (169, "K.w717789 60", "K.w717789 54"),
        (173, "h.w978070 60", "h.w978070 54"),
    ]),
    "M97351": ("663b1baca266f6569d33359f2f447a2690cb1384501271d891bb94c0ea1e3e00", [
        (236, "K.w717789 60", "K.w717789 9"),
    ]),
    "M70656": ("082c691c6363f4df05b5ddd3442f76be21296c5147aa4dd74ca40a4a957d9fad", [
        (133, "K.w717789 60", "K.w717789 9"),
        (170, "hy, hD,", "hy, hD.trans (add_le_add le_rfl w773342),"),
    ]),
}


def adapt(stem: str, source: bytes) -> bytes:
    if stem not in CHANGES:
        return source
    expected, replacements = CHANGES[stem]
    if sha256(source).hexdigest() != expected:
        raise ValueError(f"Unexpected Project 11 version in {stem}")
    lines = source.decode("utf-8").splitlines(keepends=True)
    for number, old, new in replacements:
        if lines[number - 1].count(old) != 1:
            raise ValueError(f"Unexpected line {number} in {stem}")
        lines[number - 1] = lines[number - 1].replace(old, new)
    return "".join(lines).encode("utf-8")
