{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorBarDual where

-- The actual normalized linear-Hom bar complex is presented by the
-- genuine F₂ direct sum on nonempty squarefree tensor words. Its
-- differential matrix is exactly the transpose of adjacent exterior
-- multiplication. Atomic basis words are the previously checked
-- primitive cocycles, with their literal representatives retained.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coordinates
import HopfInvariantOne.Algebra.LinearHomGroup as LinearHom
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product
import HopfInvariantOne.Algebra.ExteriorPrimitiveDetection as Detection
import HopfInvariantOne.Algebra.ExteriorFiniteIndices as Indices
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sum

module Construction (n : ℕ) where
  module P = Detection.Construction n
  module W = P.W
  module N = P.N
  module C = W.C
  module D = W.Cohomology
  private
    R = W.Res.R
    K = W.Res.K
    module I = Indices.Construction n
    module BS = CommRingStr (BoolCR .snd)
    module BT = RingTheory (CommRing→Ring BoolCR)

  module At (q : ℕ) where
    private
      module S = Selection.Construction (N.Word q) (λ _ → AC.Scalars)
      module F = Coordinates.Canonical (N.Word q) (I.normal-discrete q) AC.Scalars
      module E = LinearHom.FreeEvaluation R (N.Word q) K

    Group : AbGroup ℓ-zero
    Group = S.Total

    basis : N.Word q → AbGroupHom AC.Scalars Group
    basis = S.basis

    equivalence : AbGroupEquiv Group (D.Cochains q)
    equivalence = compGroupEquiv (F.equivalence (I.normal-finite q)) (invGroupEquiv E.equivalence)

    forward : AbGroupHom Group (D.Cochains q)
    forward = GroupEquiv→GroupHom equivalence
    backward : AbGroupHom (D.Cochains q) Group
    backward = GroupEquiv→GroupHom (invGroupEquiv equivalence)

    coefficient : N.Word q → Group .fst → Bool
    coefficient v x = F.forward .fst x v

    coefficient-evaluation : (v : N.Word q) (x : Group .fst)
      → coefficient v x ≡ forward .fst x .fst (N.At.generator q v)
    coefficient-evaluation v x = sym (cong (λ f → f v) (secEq (E.equivalence .fst) (F.forward .fst x)))

    inverse-coefficient : (v : N.Word q) (f : D.Cochains q .fst)
      → coefficient v (backward .fst f) ≡ f .fst (N.At.generator q v)
    inverse-coefficient v f = coefficient-evaluation v (backward .fst f)
      ∙ cong (λ h → h .fst (N.At.generator q v)) (secEq (equivalence .fst) f)

    on-atomic-word : (w : W.Word q)
      → forward .fst (basis (W.factors q w) .fst true) ≡ W.cochain q w
    on-atomic-word w = cong (invEq (E.equivalence .fst)) (funExt same)
      ∙ retEq (E.equivalence .fst) (W.cochain q w)
      where
      same : (v : N.Word q)
        → F.forward .fst (basis (W.factors q w) .fst true) v ≡ W.cochain q w .fst (N.At.generator q v)
      same v = cases (I.normal-discrete q (W.factors q w) v)
        where
        cases : Dec (W.factors q w ≡ v)
          → F.forward .fst (basis (W.factors q w) .fst true) v ≡ W.cochain q w .fst (N.At.generator q v)
        cases (yes p) = cong (F.forward .fst (basis (W.factors q w) .fst true)) (sym p)
          ∙ F.basis-diagonal (W.factors q w) true
          ∙ sym (W.cochain-generator q w v ∙ cong (W.value q w) (sym p) ∙ P.value-self q w)
        cases (no unequal) = F.basis-off-diagonal (W.factors q w) v unequal true
          ∙ sym (W.cochain-generator q w v ∙ P.value-other q w v (λ p → unequal (sym p)))

    forward-injective : {x y : Group .fst} → forward .fst x ≡ forward .fst y → x ≡ y
    forward-injective {x} {y} p = sym (retEq (equivalence .fst) x) ∙ cong (backward .fst) p ∙ retEq (equivalence .fst) y

  d : (q : ℕ) → AbGroupHom (At.Group q) (At.Group (suc q))
  d q = compGroupHom (compGroupHom (At.forward q) (D.differential q)) (At.backward (suc q))

  d-image : (q : ℕ) (x : At.Group q .fst)
    → At.forward (suc q) .fst (d q .fst x) ≡ D.differential q .fst (At.forward q .fst x)
  d-image q x = secEq (At.equivalence (suc q) .fst) (D.differential q .fst (At.forward q .fst x))

  d-squared : (q : ℕ) (x : At.Group q .fst)
    → d (suc q) .fst (d q .fst x) ≡ AbGroupStr.0g (At.Group (suc (suc q)) .snd)
  d-squared q x = At.forward-injective (suc (suc q))
    (d-image (suc q) (d q .fst x) ∙ cong (D.differential (suc q) .fst) (d-image q x)
      ∙ D.differential-squared q (At.forward q .fst x)
      ∙ sym (IsGroupHom.pres1 (At.forward (suc (suc q)) .snd)))

  maybeCoefficient : (q : ℕ) → Maybe (N.Word q) → At.Group q .fst → Bool
  maybeCoefficient q nothing x = false
  maybeCoefficient q (just v) x = At.coefficient q v x

  private
    maybe-evaluation : (q : ℕ) (v : Maybe (N.Word q)) (x : At.Group q .fst)
      → At.forward q .fst x .fst (C.basisValue q v) ≡ maybeCoefficient q v x
    maybe-evaluation q nothing x = IsLeftModuleHom.pres0 (At.forward q .fst x .snd)
    maybe-evaluation q (just v) x = sym (At.coefficient-evaluation q v x)

    first-face-zero : (q : ℕ) (v : N.Word (suc q)) (x : At.Group q .fst)
      → At.forward q .fst x .fst (C.face q Fin.zero .fst (N.At.generator (suc q) v)) ≡ false
    first-face-zero q (a , v) x = cong (At.forward q .fst x .fst) (C.face-generator q Fin.zero (a , v))
      ∙ cong (At.forward q .fst x .fst)
        (sym (FM.Construction.scalar-generator R (N.Word q) v (Squarefree.monomial n (a .fst))))
      ∙ IsLeftModuleHom.pres⋆ (At.forward q .fst x .snd) (Squarefree.monomial n (a .fst)) (N.At.generator q v)
      ∙ cong (λ b → BS._·_ b (At.forward q .fst x .fst (N.At.generator q v)))
        (Product.augmentation-monomial n (a .fst) ∙ a .snd)
      ∙ BT.0LeftAnnihilates (At.forward q .fst x .fst (N.At.generator q v))

  d-coefficient : (q : ℕ) (v : N.Word (suc q)) (x : At.Group q .fst)
    → At.coefficient (suc q) v (d q .fst x)
      ≡ Sum.Summation.sumFin AC.Scalars (suc q)
          (λ i → maybeCoefficient q (C.F.tailFace q i v) x)
  d-coefficient q v x = At.inverse-coefficient (suc q) v (D.differential q .fst (At.forward q .fst x))
    ∙ Sum.HomSummation.preserves-sum
      (FM.Maps.underlying R {M = N.At.Free q} {N = K} (At.forward q .fst x)) (suc (suc q))
      (λ i → C.face q i .fst (N.At.generator (suc q) v))
    ∙ cong₂ BS._+_ (first-face-zero q v x)
      (Sum.Summation.sum-cong AC.Scalars (suc q)
        (λ i → At.forward q .fst x .fst (C.face q (Fin.suc i) .fst (N.At.generator (suc q) v)))
        (λ i → maybeCoefficient q (C.F.tailFace q i v) x)
        (λ i → cong (At.forward q .fst x .fst) (C.face-generator q (Fin.suc i) v)
          ∙ maybe-evaluation q (C.F.tailFace q i v) x))
    ∙ BS.+IdL (Sum.Summation.sumFin AC.Scalars (suc q) (λ i → maybeCoefficient q (C.F.tailFace q i v) x))

  atomic-closed : (q : ℕ) (w : W.Word q)
    → d q .fst (At.basis q (W.factors q w) .fst true) ≡ AbGroupStr.0g (At.Group (suc q) .snd)
  atomic-closed q w = cong (At.backward (suc q) .fst)
    (cong (D.differential q .fst) (At.on-atomic-word q w)
      ∙ LinearHom.Construction.hom-path R (N.At.Free (suc q)) K (funExt (W.closed q w)))
    ∙ IsGroupHom.pres1 (At.backward (suc q) .snd)
