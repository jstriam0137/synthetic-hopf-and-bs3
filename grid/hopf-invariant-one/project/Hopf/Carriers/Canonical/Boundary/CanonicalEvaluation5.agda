{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Canonical.Boundary.CanonicalEvaluation5 where

-- Generated retained-input successor 5. Its input is entirely
-- combinatorial: lower input, target certificates, and lower input
-- paths over the actual program paths. No cochain filling space is
-- declared proposition-valued. Interpretation retains normalization.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Hopf.Foundations.NormalizedAssociativity using (strictPrecomposeAsComposition)
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Foundations.NormalizedCellOperators as Operators
import Hopf.Foundations.NormalizedHomotopyCorner as Corner
import Hopf.Foundations.NormalizedOperatorSquare as Square
import Hopf.Carriers.Canonical.Boundary.CanonicalExtensionData5 as Environment
import Hopf.Carriers.Canonical.Boundary.CanonicalEvaluation4 as Previous
import Hopf.Carriers.Canonical.Boundary.CanonicalEvaluationIdentity4 as PreviousIdentity
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductivePathEndpointCast as Endpoint
import Hopf.Foundations.NormalizedOperatorPrecomposedSquare as Precomposed
import Hopf.Carriers.Induction.CarrierRestrictionData5 as Programs

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module S = Cochains.Construction Cell proper inclusive weaken rank
    using (Region; Certificate; Below; includeFaces; mapCertificate;
      Cochain4; Cochain5; Cochain9; cochain5; layer5;
      const4; const5; const9; res4; res5; res9)
  module Env = Environment.Construction Cell proper inclusive weaken rank ident
    T propT inside X using (Selection; drop; module E; module Solid)
  module E = Env.E
  module Prior = Previous.Construction Cell proper inclusive weaken rank ident
    T propT inside X using (module P; module Solid)
  module P = Programs.Construction Cell Cell proper inclusive weaken rank ident
    T propT inside
    using (TotalProgram5; canonicalTotal5; mapTotal5; restrictTotal5;
      lowerProgram5; cellProgram5; insideImage; cellInclusion)

  Selection : S.Region → Type ℓ
  Selection = Env.Selection
  drop : {U : S.Region} → S.Cochain9 U X → S.Cochain5 U X
  drop = Env.drop

  lowerPair : {U V : S.Region} → P.TotalProgram5 U V → Prior.P.TotalProgram4 U V
  lowerPair pair = fst pair , P.lowerProgram5 (snd pair)

  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module ES = Env.Solid solid using (module C; module At; native; comparison)
    open ES public using (native; comparison)
    module C = ES.C
    module Natural = PreviousIdentity.Construction.Solid Cell proper inclusive weaken rank ident
      T propT inside X solid using (mapIdentity; sourceIdentity)
    module Lower = Prior.Solid solid
      using (Input; inputProp; canonical; mapInput; restrictInput; reader; restriction; readback)

    abstract
      lowerInputProp : (U V : S.Region) (propV : (p : Cell) → isProp (V p))
        (pair : Prior.P.TotalProgram4 U V) (inclusion : (p : Cell) → U p → V p)
        (faces : Selection U) → isProp (Lower.Input U V pair inclusion faces)
      lowerInputProp U V propV pair inclusion faces =
        Lower.inputProp U V propV pair inclusion faces

    Certificates : (U V : S.Region) → P.TotalProgram5 U V →
      ((p : Cell) → U p → V p) → Selection U → Type ℓ
    Certificates U V pair inclusion faces = (p : Cell) → rank p ≡ 4 → (u : S.Certificate U p) →
      Path (S.Certificate V p)
        (λ q h → fst pair p (u p (ident p)) q (faces p (u p (ident p)) q h))
        (λ q h → inclusion q (u q h))

    abstract
      certificatesProp : (U V : S.Region) (propV : (p : Cell) → isProp (V p))
        (pair : P.TotalProgram5 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
        isProp (Certificates U V pair inclusion faces)
      certificatesProp U V propV pair inclusion faces = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
        isProp→isSet (isPropΠ (λ q → isPropΠ (λ h → propV q))) _ _

    module CellInput (U V : S.Region) (pair : P.TotalProgram5 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (lower : Lower.Input U V (lowerPair pair) inclusion faces)
      (certificates : Certificates U V pair inclusion faces)
      (p : Cell) (r : rank p ≡ 4) (u : S.Certificate U p) where
      module Local = ES.At U faces p u
        using (belowFaces; localPair; localInclusion; localInput)

      family : I → Type ℓ
      family k = Lower.Input (S.Below p) V (P.cellProgram5 (snd pair) p r u k)
        (λ q h → certificates p r u (~ k) q (weaken h)) Local.belowFaces

      first : family i0
      first = Lower.restrictInput {U = S.Below p} {V = U} {W = V} (S.includeFaces u) (lowerPair pair) inclusion faces lower
      last : family i1
      last = Lower.mapInput {U = S.Below p} {V = T p} {W = V} (P.cellInclusion (fst pair) u)
        Local.localPair Local.localInclusion Local.belowFaces Local.localInput

      PathInput : Type ℓ
      PathInput = PathP family first last

      abstract
        propPathInput : ((q : Cell) → isProp (V q)) → isProp PathInput
        propPathInput propV = isOfHLevelPathP {A = family} 1
          (lowerInputProp (S.Below p) V propV (P.cellProgram5 (snd pair) p r u i1)
            (λ q h → certificates p r u i0 q (weaken h)) Local.belowFaces) first last

      canonicalPathInput : ((q : Cell) → isProp (V q)) → PathInput
      canonicalPathInput propV = isProp→PathP {B = family}
        (λ k → lowerInputProp (S.Below p) V propV (P.cellProgram5 (snd pair) p r u k)
          (λ q h → certificates p r u (~ k) q (weaken h)) Local.belowFaces) first last

    Coherence : (U V : S.Region) (pair : P.TotalProgram5 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
      Lower.Input U V (lowerPair pair) inclusion faces →
      Certificates U V pair inclusion faces → Type ℓ
    Coherence U V pair inclusion faces lower certificates =
      (p : Cell) → (r : rank p ≡ 4) → (u : S.Certificate U p) →
        CellInput.PathInput U V pair inclusion faces lower certificates p r u

    abstract
      coherenceProp : (U V : S.Region) (propV : (p : Cell) → isProp (V p))
        (pair : P.TotalProgram5 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
        (lower : Lower.Input U V (lowerPair pair) inclusion faces)
        (certificates : Certificates U V pair inclusion faces) →
        isProp (Coherence U V pair inclusion faces lower certificates)
      coherenceProp U V propV pair inclusion faces lower certificates =
        isPropΠ {A = Cell}
          {B = λ p → (r : rank p ≡ 4) → (u : S.Certificate U p) →
            CellInput.PathInput U V pair inclusion faces lower certificates p r u} λ p →
        isPropΠ {A = rank p ≡ 4}
          {B = λ r → (u : S.Certificate U p) →
            CellInput.PathInput U V pair inclusion faces lower certificates p r u} λ r →
        isPropΠ {A = S.Certificate U p}
          {B = λ u → CellInput.PathInput U V pair inclusion faces lower certificates p r u} λ u →
        CellInput.propPathInput U V pair inclusion faces lower certificates p r u propV

    -- A nested Σ shares the already checked cubical composition machinery.
    -- This retains exactly the lower input, certificates, and complete
    -- dependent input paths; no field is hidden or discarded.
    Input : (U V : S.Region) (pair : P.TotalProgram5 U V) →
      ((p : Cell) → U p → V p) → Selection U → Type ℓ
    Input U V pair inclusion faces =
      Σ (Lower.Input U V (lowerPair pair) inclusion faces) λ lower →
      Σ (Certificates U V pair inclusion faces) λ certificates →
        Coherence U V pair inclusion faces lower certificates

    input : {U V : S.Region} {pair : P.TotalProgram5 U V}
      {inclusion : (p : Cell) → U p → V p} {faces : Selection U}
      (lower : Lower.Input U V (lowerPair pair) inclusion faces)
      (certificates : Certificates U V pair inclusion faces) →
      Coherence U V pair inclusion faces lower certificates → Input U V pair inclusion faces
    input lower certificates cells = lower , certificates , cells

    lowerInput : {U V : S.Region} {pair : P.TotalProgram5 U V}
      {inclusion : (p : Cell) → U p → V p} {faces : Selection U} →
      Input U V pair inclusion faces → Lower.Input U V (lowerPair pair) inclusion faces
    lowerInput = fst

    certificate : {U V : S.Region} {pair : P.TotalProgram5 U V}
      {inclusion : (p : Cell) → U p → V p} {faces : Selection U} →
      Input U V pair inclusion faces → Certificates U V pair inclusion faces
    certificate witness = fst (snd witness)

    cellInput : {U V : S.Region} {pair : P.TotalProgram5 U V}
      {inclusion : (p : Cell) → U p → V p} {faces : Selection U}
      (witness : Input U V pair inclusion faces) →
      Coherence U V pair inclusion faces (lowerInput witness) (certificate witness)
    cellInput witness = snd (snd witness)

    abstract
      inputProp : (U V : S.Region) (propV : (p : Cell) → isProp (V p))
        (pair : P.TotalProgram5 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
        isProp (Input U V pair inclusion faces)
      inputProp U V propV pair inclusion faces a b i = input
        (lowerPath i) (certificatePath i)
        (isProp→PathP {B = λ j → Coherence U V pair inclusion faces (lowerPath j) (certificatePath j)}
          (λ j → coherenceProp U V propV pair inclusion faces (lowerPath j) (certificatePath j))
          (cellInput a) (cellInput b) i)
        where
        lowerPath : lowerInput a ≡ lowerInput b
        lowerPath = lowerInputProp U V propV (lowerPair pair) inclusion faces (lowerInput a) (lowerInput b)
        certificatePath : certificate a ≡ certificate b
        certificatePath = certificatesProp U V propV pair inclusion faces (certificate a) (certificate b)

    canonical : (U V : S.Region) (propV : (p : Cell) → isProp (V p))
      (pair : P.TotalProgram5 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
      Input U V pair inclusion faces
    canonical U V propV pair inclusion faces = input lower certificates
      (λ p r u → CellInput.canonicalPathInput U V pair inclusion faces lower certificates p r u propV)
      where
      lower : Lower.Input U V (lowerPair pair) inclusion faces
      lower = Lower.canonical U V propV (lowerPair pair) inclusion faces
      certificates : Certificates U V pair inclusion faces
      certificates p r u i q h = propV q
        (fst pair p (u p (ident p)) q (faces p (u p (ident p)) q h))
        (inclusion q (u q h)) i

    mapInput : {U V W : S.Region} (j : (p : Cell) → V p → W p)
      (pair : P.TotalProgram5 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
      Input U V pair inclusion faces →
      Input U W (P.mapTotal5 {U = U} {V = V} {W = W} j pair) (λ p u → j p (inclusion p u)) faces
    mapInput {U = U} {V = V} {W = W} j pair inclusion faces witness = input
      (Lower.mapInput {U = U} {V = V} {W = W} j (lowerPair pair) inclusion faces (lowerInput witness))
      (λ p r u i q h → j q (certificate witness p r u i q h))
      (λ p r u k → Lower.mapInput {U = S.Below p} {V = V} {W = W} j (P.cellProgram5 (snd pair) p r u k)
        (λ q h → certificate witness p r u (~ k) q (weaken h))
        (ES.At.belowFaces U faces p u) (cellInput witness p r u k))

    restrictInput : {U V W : S.Region} (j : (p : Cell) → U p → V p)
      (pair : P.TotalProgram5 V W) (inclusion : (p : Cell) → V p → W p) (faces : Selection V) →
      Input V W pair inclusion faces →
      Input U W (P.restrictTotal5 {U = U} {V = V} {W = W} j pair) (λ p u → inclusion p (j p u))
        (λ p u → faces p (j p u))
    restrictInput {U = U} {V = V} {W = W} j pair inclusion faces witness = input
      (Lower.restrictInput {U = U} {V = V} {W = W} j (lowerPair pair) inclusion faces (lowerInput witness))
      (λ p r u → certificate witness p r (S.mapCertificate j u))
      (λ p r u → cellInput witness p r (S.mapCertificate j u))

    reader : (U V : S.Region) (pair : P.TotalProgram5 U V) → Selection U →
      NormalizedMap (S.const9 V {X = X}) (S.const5 U {X = X})
    reader U V pair faces = strictPrecomposeNormalized (S.const9 V {X = X})
      (E.makeEnv5 U V pair) (S.const5 U {X = X}) (native U faces)

    restriction : (U V : S.Region) → ((p : Cell) → U p → V p) →
      NormalizedMap (S.const9 V {X = X}) (S.const5 U {X = X})
    restriction U V inclusion = (λ s → S.res5 inclusion {X = X} (drop s)) , (λ x → refl)

    module Reading (U V : S.Region) (pair : P.TotalProgram5 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (witness : Input U V pair inclusion faces) where
      lowerReadback : Lower.reader U V (lowerPair pair) faces ≡ Lower.restriction U V inclusion
      lowerReadback = Lower.readback U V (lowerPair pair) inclusion faces (lowerInput witness)

      module At (p : Cell) (r : rank p ≡ 4) (u : S.Certificate U p) where
        module Local = ES.At U faces p u
          using (belowFaces; localPair; localInclusion; localInput; localProjection; localCanonicalization; localTail; nativeBoundaryComparison; targetOperator; nativeOperator)

        localArgument : S.Cochain9 V X → C.LocalDomain4.Domain p
        localArgument s = E.at5 (E.makeEnv5 U V pair s) p (u p (ident p)) ,
          E.restrictEnv4 (S.includeFaces u) (E.lowerEnv5 (E.makeEnv5 U V pair s)) ,
          E.pathEnv5 (E.makeEnv5 U V pair s) p r u

        boundary : (i : I) → NormalizedMap (S.const9 V {X = X}) (S.const4 (S.Below p) {X = X})
        boundary i = postcomposeNormalized (S.const9 V {X = X}) (S.const4 U {X = X})
          (S.res4 (S.includeFaces u) {X = X}) (lowerReadback i)

        targetBoundary : (i : I) → NormalizedMap (S.const9 V {X = X}) (S.const4 (S.Below p) {X = X})
        targetBoundary i = Lower.restriction (S.Below p) V
          (λ q h → certificate witness p r u i q (weaken h))

        projection : NormalizedMap (S.const9 V {X = X}) (S.const4 (S.Below p) {X = X})
        projection = strictPrecomposeNormalized (S.const9 V {X = X}) localArgument
          (S.const4 (S.Below p) {X = X}) Local.localProjection
        first : boundary i0 ≡ projection
        first = cong (strictPrecomposeNormalized (S.const9 V {X = X}) localArgument
          (S.const4 (S.Below p) {X = X})) Local.localCanonicalization
        local : projection ≡ targetBoundary i0
        local = cong (strictPrecomposeNormalized (S.const9 V {X = X}) localArgument
          (S.const4 (S.Below p) {X = X})) Local.localTail
        base : boundary i0 ≡ targetBoundary i0
        base = cong (strictPrecomposeNormalized (S.const9 V {X = X}) localArgument
          (S.const4 (S.Below p) {X = X})) Local.nativeBoundaryComparison

        nativeStart : first i0 ≡ targetBoundary i1
        nativeStart = Lower.readback (S.Below p) V (P.cellProgram5 (snd pair) p r u i0)
          (λ q h → certificate witness p r u i1 q (weaken h)) Local.belowFaces
          (cellInput witness p r u i0)

        nativeLast : first i1 ≡ targetBoundary i0
        nativeLast = Lower.readback (S.Below p) V (P.cellProgram5 (snd pair) p r u i1)
          (λ q h → certificate witness p r u i0 q (weaken h)) Local.belowFaces
          (cellInput witness p r u i1)

        rawHomotopy : PathP (λ k → first k ≡ targetBoundary (~ k)) nativeStart nativeLast
        rawHomotopy k = Lower.readback (S.Below p) V (P.cellProgram5 (snd pair) p r u k)
          (λ q h → certificate witness p r u (~ k) q (weaken h)) Local.belowFaces
          (cellInput witness p r u k)

        sourceCertificate : Id.Identity nativeStart (λ i → boundary i)
        sourceCertificate = Natural.sourceIdentity {U = S.Below p} {V = U} {W = V}
          (S.includeFaces u) (lowerPair pair) inclusion faces (lowerInput witness)

        mapCertificate : Id.Identity nativeLast local
        mapCertificate = Natural.mapIdentity {U = S.Below p} {V = T p} {W = V}
          (P.cellInclusion (fst pair) u) Local.localPair Local.localInclusion Local.belowFaces Local.localInput

        homotopy : PathP (λ k → first k ≡ targetBoundary (~ k)) (λ i → boundary i) local
        homotopy = Endpoint.cast {A = λ k → first k ≡ targetBoundary (~ k)}
          {a = nativeStart} {b = λ i → boundary i} {c = nativeLast} {d = local}
          sourceCertificate mapCertificate rawHomotopy

        boundarySquare : PathP (λ i → boundary i ≡ targetBoundary i) base refl
        boundarySquare = Corner.Structure.corner (S.const9 V {X = X})
          (S.const4 (S.Below p) {X = X})
          {a = boundary i0} {b = projection} {c = targetBoundary i0} {d = boundary i1}
          first local (λ i → boundary i) (λ i → targetBoundary i) homotopy

        rawOperator : (i : I) → Operators.Operators (S.const9 V {X = X})
          (S.const4 (S.Below p) {X = X}) (targetBoundary i)
        rawOperator i = (λ s → S.layer5 (drop s) p r (certificate witness p r u i)) , (λ x → refl)

        operatorComparison : PathP (λ i → Operators.Operators (S.const9 V {X = X})
            (S.const4 (S.Below p) {X = X}) (boundary i))
          ((λ s → fst (Local.nativeOperator r) (localArgument s)) , snd (Local.nativeOperator r))
          (rawOperator i1)
        operatorComparison = Precomposed.Construction.path (S.const9 V {X = X}) localArgument
          (S.const4 (S.Below p) {X = X})
          {a = Local.nativeBoundaryComparison i0} {b = Local.nativeBoundaryComparison i1} {c = boundary i1}
          Local.nativeBoundaryComparison (λ i → boundary i) (λ i → targetBoundary i) boundarySquare
          (Local.targetOperator r) {last = rawOperator i1} (λ i → rawOperator i)

      result : reader U V pair faces ≡ restriction U V inclusion
      result i =
        (λ s → S.cochain5 (fst (lowerReadback i) s)
          (λ p r u → fst (At.operatorComparison p r u i) s)) ,
        (λ x k → S.cochain5 (snd (lowerReadback i) x k)
          (λ p r u → snd (At.operatorComparison p r u i) x k))

    readback : (U V : S.Region) (pair : P.TotalProgram5 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
      Input U V pair inclusion faces → reader U V pair faces ≡ restriction U V inclusion
    readback = Reading.result

    readerComparison : (m : C.Model5) (U V : S.Region) (pair : P.TotalProgram5 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (witness : Input U V pair inclusion faces) →
      composeNormalized (S.const9 V {X = X}) (E.constEnv5 U) (S.const5 U {X = X})
        (E.makePair5 U V pair) (C.readEnvPair5 m U) ≡ restriction U V inclusion
    readerComparison m U V pair inclusion faces witness =
      sym (strictPrecomposeAsComposition (S.const9 V {X = X}) (E.makeEnv5 U V pair)
        (S.const5 U {X = X}) (C.readEnvPair5 m U))
      ∙ cong (strictPrecomposeNormalized (S.const9 V {X = X}) (E.makeEnv5 U V pair)
          (S.const5 U {X = X})) (comparison m U faces)
      ∙ readback U V pair inclusion faces witness
