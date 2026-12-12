"""Choose dependency cuts for the safe stable-stem build."""
import re
from graphlib import TopologicalSorter

from source_audit import code_only


def closures(modules):
    imports = {}
    for name, body in modules.items():
        code = code_only(body.decode("utf-8-sig"))
        names = re.findall(r'(?<![\w-])import\s+([^\s;(){}]+)', code)
        imports[name] = {m for m in names if m in modules}
    result = {}
    for n in TopologicalSorter(imports).static_order():
        result[n] = {n}.union(*(result[x] for x in imports[n]))
    return result


def groups(cl, lookup):
    def domain(a):
        return cl[lookup(a)]
    def shared(*names):
        return set.intersection(*(domain(n) for n in names))
    def anyof(*names):
        return set.union(*(domain(n) for n in names))

    geo = domain("CarrierProfile")
    octa = anyof("BS3TorusCharacteristicClass", "SourceAlignedCoordinate")
    algebra = anyof("CayleyDicksonOrder", "SeventhStem")
    crossing = octa & algebra
    mix = anyof("MixedProjectiveMapCross", "MixedSlantObstruction", "MixedCharacteristicPower")
    # Shared intersections must precede the workers that diverge from them.
    yield "Base", geo & (octa | algebra | mix)
    yield "Shared", crossing | (mix & octa)
    yield "Motion", (shared("CarrierCommonCaps", "TwoPoleFixedActionSquare")
           | shared("CarrierPoleNormalizationUnit", "TwoPoleFixedActionSquare"))
    yield "Links", (geo
           & anyof("IncomingPointLeft", "IncomingPointRight")
           & anyof("CarrierCommonCaps", "CarrierPoleNormalizationUnit", "CarrierSouthScalarTargetBeta"))
    yield "Incoming", anyof("IncomingPointLeft", "IncomingPointRight")
    yield "Reader", (shared("CarrierCommonCaps", "CarrierPoleNormalizationUnit")
           | shared("CarrierCommonCaps", "CarrierNorthScalarTargetBeta")
           | shared("CarrierCommonCaps", "IncomingPointLeft")
           | shared("CarrierCommonCaps", "IncomingPointRight"))
    yield "Action", anyof("TwoPoleFixedActionSquare", "TwoPoleMarkedActionProjection")
    yield "Frames", domain("CarrierCommonCaps")
    yield "Torus", (domain("CarrierPoleNormalizationUnit")
           | shared("CarrierNorthScalarTargetBeta", "CarrierSouthScalarTargetBeta")
           | shared("CarrierNorthCapRoute", "CarrierSouthCapRoute"))
    yield "Fixed", shared("CarrierNorthReaderImage", "CarrierSouthReaderImage")

    north = anyof("ProfileAssemblyNorth", "CarrierNorthRoutes")
    south = anyof("ProfileAssemblySouth", "CarrierSouthRoutes")
    yield "SharedImages", north & south
    yield "LeftReaders", domain("CarrierNorthScalarTargetBeta")
    yield "RightReaders", domain("CarrierSouthScalarTargetBeta")
    yield "Plane", shared("IncomingTargetNorthBinding", "IncomingTargetSouthBinding")
    for p in ["North", "South"]:
        yield p + "Calibration", domain("CarrierNorthCalibration" if p == "North" else "CarrierSouthSource")
        yield p + "Face", domain("CarrierNorthCoreAdjustedData" if p == "North" else "CarrierSouthCoreAdjustedData")
        cap = anyof("Carrier" + p + "CapRoute", ("CarrierNorth" if p == "North" else "ProfileAssemblySouth") + "PlaneAdjustedImage")
        yield p + "Cap", cap
        yield p + "Target", domain("ProfileAssembly" + p + "Target")
        yield p + "Beta", domain(("CarrierNorth" if p == "North" else "ProfileAssemblySouth") + "CoreAdjustedImage")
        yield p + "Routes", domain("ProfileAssembly" + p) | domain("Carrier" + p + "Routes")
        yield p + "Incoming", domain("IncomingTarget" + p + "Binding")
    yield "Finite", domain("ProfileAssemblyFinite")
    yield "Carrier", geo
    # The octahedral geometry can run alongside the two poles.
    yield "Axis", shared("CohomologicalContraction", "PolarAgreement")
    yield "Cohomology", domain("CohomologicalContraction")
    yield "Polar", domain("PolarAgreement")
    yield "Characteristic", octa
    # Split the Steenrod calculation, then collect its applications.
    yield "Slant", mix
    yield "Foundations", (shared("ColoredJoinBinaryRowRank", "LowTwelveNonzero")
           | shared("ColoredJoinRadialColumn", "PrimitiveBinaryCobarCardinality")
           | shared("MappingCupDelooping", "ColoredJoinRadialColumn"))
    yield "Dual", anyof("PrimitiveBinaryCobarCardinality", "PrimitiveBinaryCobarRank")
    yield "Radial", anyof("ColoredJoinRadialColumn", "ColoredJoinPageSizes")
    yield "Cups", anyof("MappingCupDelooping", "PowerPolynomial")
    yield "Rank", domain("ColoredJoinBinaryRowRank")
    yield "Low", anyof("LowTwelveNonzero", "QuaternionicFiniteBound")
    yield "Binary", domain("BinaryPeriod")
    yield "Adem", domain("LowSpan24")
    yield "Markers", (shared("FivePrimaryDecomposition", "PrimaryMarkers")
           | shared("FivePrimaryDecomposition", "QuotientThree")
           | shared("FivePrimaryDecomposition", "DoubleHalves"))
    yield "Nine", domain("FivePrimaryDecomposition")
    yield "Pairings", (anyof("CubePairing", "CartanHigher",
             "OddCoordinate", "FiveKernel", "SlantReduction", "SlantSix", "RimRunJames", "EulerSection"))
    yield "Coordinates", anyof("PrimaryMarkers", "QuotientThree", "DoubleHalves")
    yield "Later", domain("SeventhStem")
    yield "Complete", set(cl)

# Priorities follow the longest remaining dependent chains. A reservation is a
# scheduling estimate in MiB, distinct from the per-compiler heap limit.
CHAIN = ("Base Shared Motion Reader Action Frames Fixed Foundations Slant Dual "
         "Radial Cups Rank Low Binary Adem Markers Nine Later").split()
RESERVE = {"Base": 1800, "Motion": 1200, "Links": 1200, "Shared": 1300,
           "Incoming": 3300, "Finite": 4500, "Carrier": 3700,
           "Low": 4100, "Binary": 4500, "Rank": 3900, "Adem": 6100,
           "Coordinates": 4000, "Markers": 6100, "Nine": 7200,
           "Later": 8900, "Complete": 14900, "Characteristic": 3900}


def schedule(cl, clients):
    def lookup(short):
        match, = [n for n in cl if n.split(".")[-1] == short]
        return match

    owner = {}
    tasks = {}
    for name, area in groups(cl, lookup):
        new = area - owner.keys()
        if not new:
            continue
        targets = set(new)
        for t in new:
            targets.difference_update(cl[t] - {t})
        roots = clients if name == "Complete" else sorted(targets)
        closure = set().union(*(cl[n] for n in roots))
        assert closure - owner.keys() == new, (name, sorted(closure ^ area)[:10])
        prior = {owner[n] for n in closure - new}
        reserve = RESERVE.get(name, 3400 if name.startswith(("South", "North")) else 2850)
        tasks[name] = dict(imports=roots, needs=sorted(prior), count=len(new),
                           reserve=reserve, heap=max(5450, reserve + 1500),
                           priority=2 if name in CHAIN else 1)
        owner.update(dict.fromkeys(new, name))
    assert owner.keys() == cl.keys()
    return tasks
