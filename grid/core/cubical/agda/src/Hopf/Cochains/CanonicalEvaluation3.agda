{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Cochains.CanonicalEvaluation3 where

-- Generated retained-input successor 3. Its input is entirely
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
import Hopf.Cochains.CanonicalExtensionData3 as Environment
import Hopf.Cochains.CanonicalEvaluation2 as Previous
import Hopf.Carriers.Induction.CarrierRestrictionData3 as Programs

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
      Cochain2; Cochain3; Cochain9; cochain3; layer3;
      const2; const3; const9; res2; res3; res9)
  module Env = Environment.Construction Cell proper inclusive weaken rank ident
    T propT inside X using (Selection; drop; module E; module Solid)
  module E = Env.E
  module Prior = Previous.Construction Cell proper inclusive weaken rank ident
    T propT inside X using (module P; module Solid)
  module P = Programs.Construction Cell Cell proper inclusive weaken rank ident
    T propT inside
    using (TotalProgram3; canonicalTotal3; mapTotal3; restrictTotal3;
      lowerProgram3; cellProgram3; insideImage; cellInclusion)

  Selection : S.Region → Type ℓ
  Selection = Env.Selection
  drop : {U : S.Region} → S.Cochain9 U X → S.Cochain3 U X
  drop = Env.drop

  lowerPair : {U V : S.Region} → P.TotalProgram3 U V → Prior.P.TotalProgram2 U V
  lowerPair pair = fst pair , P.lowerProgram3 (snd pair)

  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module ES = Env.Solid solid using (module C; module At; native; comparison; nativeSource; comparisonSource)
    open ES public using (native; comparison; nativeSource; comparisonSource)
    module C = ES.C
    module Lower = Prior.Solid solid
      using (Input; inputProp; canonical; mapInput; restrictInput; reader; restriction; readback)

    Certificates : (U V : S.Region) → P.TotalProgram3 U V →
      ((p : Cell) → U p → V p) → Selection U → Type ℓ
    Certificates U V pair inclusion faces = (p : Cell) → rank p ≡ 2 → (u : S.Certificate U p) →
      Path (S.Certificate V p)
        (λ q h → fst pair p (u p (ident p)) q (faces p (u p (ident p)) q h))
        (λ q h → inclusion q (u q h))

    certificatesProp : (U V : S.Region) (propV : (p : Cell) → isProp (V p))
      (pair : P.TotalProgram3 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
      isProp (Certificates U V pair inclusion faces)
    certificatesProp U V propV pair inclusion faces = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (isPropΠ (λ q → isPropΠ (λ h → propV q))) _ _

    module CellInput (U V : S.Region) (pair : P.TotalProgram3 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (lower : Lower.Input U V (lowerPair pair) inclusion faces)
      (certificates : Certificates U V pair inclusion faces)
      (p : Cell) (r : rank p ≡ 2) (u : S.Certificate U p) where
      module Local = ES.At U faces p u
        using (belowFaces; localPair; localInclusion; localInput)

      family : I → Type ℓ
      family k = Lower.Input (S.Below p) V (P.cellProgram3 (snd pair) p r u k)
        (λ q h → certificates p r u (~ k) q (weaken h)) Local.belowFaces

      first : family i0
      first = Lower.restrictInput (S.includeFaces u) (lowerPair pair) inclusion faces lower
      last : family i1
      last = Lower.mapInput (P.cellInclusion (fst pair) u)
        Local.localPair Local.localInclusion Local.belowFaces Local.localInput

      PathInput : Type ℓ
      PathInput = PathP family first last

      propPathInput : ((q : Cell) → isProp (V q)) → isProp PathInput
      propPathInput propV = isOfHLevelPathP 1
        (Lower.inputProp (S.Below p) V propV (P.cellProgram3 (snd pair) p r u i1)
          (λ q h → certificates p r u i0 q (weaken h)) Local.belowFaces) first last

      canonicalPathInput : ((q : Cell) → isProp (V q)) → PathInput
      canonicalPathInput propV = isProp→PathP
        (λ k → Lower.inputProp (S.Below p) V propV (P.cellProgram3 (snd pair) p r u k)
          (λ q h → certificates p r u (~ k) q (weaken h)) Local.belowFaces) first last

    Coherence : (U V : S.Region) (pair : P.TotalProgram3 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
      Lower.Input U V (lowerPair pair) inclusion faces →
      Certificates U V pair inclusion faces → Type ℓ
    Coherence U V pair inclusion faces lower certificates =
      (p : Cell) → (r : rank p ≡ 2) → (u : S.Certificate U p) →
        CellInput.PathInput U V pair inclusion faces lower certificates p r u

    coherenceProp : (U V : S.Region) (propV : (p : Cell) → isProp (V p))
      (pair : P.TotalProgram3 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (lower : Lower.Input U V (lowerPair pair) inclusion faces)
      (certificates : Certificates U V pair inclusion faces) →
      isProp (Coherence U V pair inclusion faces lower certificates)
    coherenceProp U V propV pair inclusion faces lower certificates =
      isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
        CellInput.propPathInput U V pair inclusion faces lower certificates p r u propV

    record Input (U V : S.Region) (pair : P.TotalProgram3 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U) : Type ℓ where
      constructor input
      field
        lowerInput : Lower.Input U V (lowerPair pair) inclusion faces
        certificate : Certificates U V pair inclusion faces
        cellInput : Coherence U V pair inclusion faces lowerInput certificate
    open Input public

    inputProp : (U V : S.Region) (propV : (p : Cell) → isProp (V p))
      (pair : P.TotalProgram3 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
      isProp (Input U V pair inclusion faces)
    inputProp U V propV pair inclusion faces a b i = input
      (lowerPath i) (certificatePath i)
      (isProp→PathP
        (λ j → coherenceProp U V propV pair inclusion faces (lowerPath j) (certificatePath j))
        (cellInput a) (cellInput b) i)
      where
      lowerPath : lowerInput a ≡ lowerInput b
      lowerPath = Lower.inputProp U V propV (lowerPair pair) inclusion faces (lowerInput a) (lowerInput b)
      certificatePath : certificate a ≡ certificate b
      certificatePath = certificatesProp U V propV pair inclusion faces (certificate a) (certificate b)

    canonical : (U V : S.Region) (propV : (p : Cell) → isProp (V p))
      (pair : P.TotalProgram3 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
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
      (pair : P.TotalProgram3 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
      Input U V pair inclusion faces →
      Input U W (P.mapTotal3 j pair) (λ p u → j p (inclusion p u)) faces
    mapInput j pair inclusion faces witness = input
      (Lower.mapInput j (lowerPair pair) inclusion faces (lowerInput witness))
      (λ p r u i q h → j q (certificate witness p r u i q h))
      (λ p r u k → Lower.mapInput j (P.cellProgram3 (snd pair) p r u k)
        (λ q h → certificate witness p r u (~ k) q (weaken h))
        (ES.At.belowFaces _ faces p u) (cellInput witness p r u k))

    restrictInput : {U V W : S.Region} (j : (p : Cell) → U p → V p)
      (pair : P.TotalProgram3 V W) (inclusion : (p : Cell) → V p → W p) (faces : Selection V) →
      Input V W pair inclusion faces →
      Input U W (P.restrictTotal3 j pair) (λ p u → inclusion p (j p u))
        (λ p u → faces p (j p u))
    restrictInput j pair inclusion faces witness = input
      (Lower.restrictInput j (lowerPair pair) inclusion faces (lowerInput witness))
      (λ p r u → certificate witness p r (S.mapCertificate j u))
      (λ p r u → cellInput witness p r (S.mapCertificate j u))

    reader : (U V : S.Region) (pair : P.TotalProgram3 U V) → Selection U →
      NormalizedMap (S.const9 V {X = X}) (S.const3 U {X = X})
    reader U V pair faces = strictPrecomposeNormalized (S.const9 V {X = X})
      (E.makeEnv3 U V pair) (S.const3 U {X = X}) (native U faces)

    restriction : (U V : S.Region) → ((p : Cell) → U p → V p) →
      NormalizedMap (S.const9 V {X = X}) (S.const3 U {X = X})
    restriction U V inclusion = (λ s → S.res3 inclusion {X = X} (drop s)) , (λ x → refl)

    module Reading (U V : S.Region) (pair : P.TotalProgram3 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (witness : Input U V pair inclusion faces) where
      lowerReadback = Lower.readback U V (lowerPair pair) inclusion faces (lowerInput witness)

      module At (p : Cell) (r : rank p ≡ 2) (u : S.Certificate U p) where
        module Local = ES.At U faces p u
          using (belowFaces; localCanonicalization; localTail; nativeBoundaryComparison; nativeOperator)

        localArgument : S.Cochain9 V X → C.LocalDomain2.Domain p
        localArgument s = E.at3 (E.makeEnv3 U V pair s) p (u p (ident p)) ,
          E.restrictEnv2 (S.includeFaces u) (E.lowerEnv3 (E.makeEnv3 U V pair s)) ,
          E.pathEnv3 (E.makeEnv3 U V pair s) p r u

        boundary : (i : I) → NormalizedMap (S.const9 V {X = X}) (S.const2 (S.Below p) {X = X})
        boundary i = postcomposeNormalized (S.const9 V {X = X}) (S.const2 U {X = X})
          (S.res2 (S.includeFaces u) {X = X}) (lowerReadback i)

        targetBoundary : (i : I) → NormalizedMap (S.const9 V {X = X}) (S.const2 (S.Below p) {X = X})
        targetBoundary i = Lower.restriction (S.Below p) V
          (λ q h → certificate witness p r u i q (weaken h))

        first = cong (strictPrecomposeNormalized (S.const9 V {X = X}) localArgument
          (S.const2 (S.Below p) {X = X})) Local.localCanonicalization
        local = cong (strictPrecomposeNormalized (S.const9 V {X = X}) localArgument
          (S.const2 (S.Below p) {X = X})) Local.localTail
        base = cong (strictPrecomposeNormalized (S.const9 V {X = X}) localArgument
          (S.const2 (S.Below p) {X = X})) Local.nativeBoundaryComparison

        homotopy : PathP (λ k → first k ≡ targetBoundary (~ k)) (λ i → boundary i) local
        homotopy k = Lower.readback (S.Below p) V (P.cellProgram3 (snd pair) p r u k)
          (λ q h → certificate witness p r u (~ k) q (weaken h)) Local.belowFaces
          (cellInput witness p r u k)

        boundarySquare : PathP (λ i → boundary i ≡ targetBoundary i) base refl
        boundarySquare = Corner.Structure.corner (S.const9 V {X = X})
          (S.const2 (S.Below p) {X = X}) first local (λ i → boundary i) (λ i → targetBoundary i) homotopy

        rawOperator : (i : I) → Operators.Operators (S.const9 V {X = X})
          (S.const2 (S.Below p) {X = X}) (targetBoundary i)
        rawOperator i = (λ s → S.layer3 (drop s) p r (certificate witness p r u i)) , (λ x → refl)

        operatorComparison : PathP (λ i → Operators.Operators (S.const9 V {X = X})
            (S.const2 (S.Below p) {X = X}) (boundary i))
          ((λ s → fst (Local.nativeOperator r) (localArgument s)) , snd (Local.nativeOperator r))
          (rawOperator i1)
        operatorComparison = Square.Structure.path (S.const9 V {X = X})
          (S.const2 (S.Below p) {X = X}) (λ i → boundary i) (λ i → targetBoundary i) base boundarySquare (λ i → rawOperator i)

      result : reader U V pair faces ≡ restriction U V inclusion
      result i =
        (λ s → S.cochain3 (fst (lowerReadback i) s)
          (λ p r u → fst (At.operatorComparison p r u i) s)) ,
        (λ x k → S.cochain3 (snd (lowerReadback i) x k)
          (λ p r u → snd (At.operatorComparison p r u i) x k))

    readback : (U V : S.Region) (pair : P.TotalProgram3 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
      Input U V pair inclusion faces → reader U V pair faces ≡ restriction U V inclusion
    readback = Reading.result

    mapReadback : {U V W : S.Region} (j : (p : Cell) → V p → W p)
      (pair : P.TotalProgram3 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (witness : Input U V pair inclusion faces) →
      cong (strictPrecomposeNormalized (S.const9 W {X = X}) (S.res9 j {X = X})
        (S.const3 U {X = X})) (readback U V pair inclusion faces witness)
      ≡ readback U W (P.mapTotal3 j pair) (λ p u → j p (inclusion p u)) faces
          (mapInput j pair inclusion faces witness)
    mapReadback j pair inclusion faces witness = refl

    sourceReadback : {U V W : S.Region} (j : (p : Cell) → U p → V p)
      (pair : P.TotalProgram3 V W) (inclusion : (p : Cell) → V p → W p) (faces : Selection V)
      (witness : Input V W pair inclusion faces) →
      cong (postcomposeNormalized (S.const9 W {X = X}) (S.const3 V {X = X})
        (S.res3 j {X = X})) (readback V W pair inclusion faces witness)
      ≡ readback U W (P.restrictTotal3 j pair) (λ p u → inclusion p (j p u))
          (λ p u → faces p (j p u)) (restrictInput j pair inclusion faces witness)
    sourceReadback j pair inclusion faces witness = refl

    readerComparison : (m : C.Model3) (U V : S.Region) (pair : P.TotalProgram3 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (witness : Input U V pair inclusion faces) →
      composeNormalized (S.const9 V {X = X}) (E.constEnv3 U) (S.const3 U {X = X})
        (E.makePair3 U V pair) (C.readEnvPair3 m U) ≡ restriction U V inclusion
    readerComparison m U V pair inclusion faces witness =
      sym (strictPrecomposeAsComposition (S.const9 V {X = X}) (E.makeEnv3 U V pair)
        (S.const3 U {X = X}) (C.readEnvPair3 m U))
      ∙ cong (strictPrecomposeNormalized (S.const9 V {X = X}) (E.makeEnv3 U V pair)
          (S.const3 U {X = X})) (comparison m U faces)
      ∙ readback U V pair inclusion faces witness
