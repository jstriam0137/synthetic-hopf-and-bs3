{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43HighWords where

-- Three coordinates suffice for the restrictions of the ten
-- primary operations to the degree-51 variable.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; 0ₕ∙; _+ₕ∙_)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import PointwiseAdem using (E; add)
open import EMTrackTest using (module F)
open import AdamsTerms using (H)
import R43FoldClasses as Classes
open IsGroupHom
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import SuspendedProjectiveClass using (K)
open import Cubical.Data.Bool using (true)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ; rUnitₖ)
open import R43Fold using (scale)
import MarkedRepresentative

open import PointwiseAdemNormalForm using (adem)
open import Cubical.Data.Unit using (tt)
import TowerProbeSecond as S
import R43HighData as Data

open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (assocₖ; commₖ)
open import ProbeCalibratedBasis using (Y)
open import ProbeCalibrationClasses using (Label; word; a₉; a₈₁; a₇₂; a₆₃; a₆₂₁; b₇; b₆₁; b₅₂; b₄₂₁; c₁)
open import ProbeCalibrationAxes using (fromᵥ)
open import ProbeR43Symbols using (symbol)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import ProbeCalibrationTests as Test
import SingleEMBasis
import R43Comparison
open import R43ThirdAdem using (sq-1-2-52)
import R43HighChange as High

H₆₀ = H (K 51) 60
pull : AbGroupHom (H Y 60) H₆₀
pull = coHomHom∙ 60 fromᵥ

private
  v₆ v₇ v₉ : Word → Bool
  v₆ (6 ∷ 3 ∷ []) = true
  v₆ _ = false
  v₇ (7 ∷ 2 ∷ []) = true
  v₇ (9 ∷ []) = true
  v₇ _ = false
  v₉ (9 ∷ []) = true
  v₉ _ = false
  module A (w : Word → Bool) = Test.Second (SingleEMBasis.Window.extend 50 9 (41 , refl)) w
  module A₁ = A v₇ using (module X; result)
  module A₂ = A v₆ using (module X; result)
  module A₃ = A v₉ using (module X; result)

  χ₁ χ₂ χ₃ : AbGroupHom H₆₀ Scalars
  χ₁ = A₁.X.χ
  χ₂ = A₂.X.χ
  χ₃ = A₃.X.χ
  l₂ l₃ : E 51 → E 60
  l₂ x = fst (symbol b₆₁) (fst fromᵥ x)
  l₃ x = fst (symbol b₄₂₁) (fst fromᵥ x)
  mix : E 51 → Bool → Bool → Bool → E 60
  mix x i j k = add 60 (scale 60 (High.axis x) i)
    (add 60 (scale 60 (l₂ x) j) (scale 60 (l₃ x) k))

standard : fst H₆₀ → E 51 → E 60
standard z x = mix x (fst χ₁ z) (fst χ₂ z) (fst χ₃ z)

private
  abstract
    sq-5-3-52 : (x : E 52) → Sq⁺ 55 5 (Sq⁺ 52 3 x) ≡ 0ₖ 60
    sq-5-3-52 = adem 52 5 3 tt

    zero52 : (x : E 51) → fst (symbol b₅₂) (fst fromᵥ x) ≡ 0ₖ 60
    zero52 x = cong (Sq⁺ 55 5) (R43Comparison.primary x ∙ sq-1-2-52 (Sq⁺ 51 1 x))
      ∙ sq-5-3-52 (Sq⁺ 51 1 x)

    zeroCase : (x : E 51) → mix x false false false ≡ 0ₖ 60
    zeroCase x = lUnitₖ 60 (add 60 (0ₖ 60) (0ₖ 60)) ∙ rUnitₖ 60 _

    terms : (i : Label) (x : E 51) → fst (symbol i) (fst fromᵥ x) ≡
      mix x (Test.bit A₁.result i) (Test.bit A₂.result i) (Test.bit A₃.result i)
    terms a₉ x = snd (symbol a₉) ∙ sym (zeroCase x)
    terms a₈₁ x = snd (symbol a₈₁) ∙ sym (zeroCase x)
    terms a₇₂ x = snd (symbol a₇₂) ∙ sym (zeroCase x)
    terms a₆₃ x = snd (symbol a₆₃) ∙ sym (zeroCase x)
    terms a₆₂₁ x = snd (symbol a₆₂₁) ∙ sym (zeroCase x)
    terms b₇ x = sym (cong (add 60 (High.axis x)) (rUnitₖ 60 (0ₖ 60)) ∙ rUnitₖ 60 _)
    terms b₆₁ x = sym (lUnitₖ 60 _ ∙ rUnitₖ 60 (l₂ x))
    terms b₅₂ x = zero52 x ∙ sym (zeroCase x)
    terms b₄₂₁ x = sym (lUnitₖ 60 _ ∙ lUnitₖ 60 (l₃ x))
    terms c₁ x = snd (symbol c₁) ∙ sym (zeroCase x)
    χ : (i : Label) (x : E 51) → standard (fst pull (word i)) x ≡
      mix x (Test.bit A₁.result i) (Test.bit A₂.result i) (Test.bit A₃.result i)
    χ i x j = mix x (Test.acts A₁.result i j) (Test.acts A₂.result i j) (Test.acts A₃.result i j)

abstract
  letter : (i : Label) (x : E 51) → fst (symbol i) (fst fromᵥ x) ≡ standard (fst pull (word i)) x
  letter i x = terms i x ∙ sym (χ i x)

  neutral : (x : E 51) → standard (0ₕ∙ 60) x ≡ 0ₖ 60
  neutral x = (λ i → mix x (pres1 (snd χ₁) i) (pres1 (snd χ₂) i) (pres1 (snd χ₃) i)) ∙ zeroCase x

private
  infixr 22 _⊕_
  _⊕_ = add 60
  abstract
    swap : (a b c d : E 60) → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
    swap a b c d = assocₖ 60 _ _ _ ∙ cong (λ z → z ⊕ d) (sym (assocₖ 60 _ _ _)
      ∙ cong (a ⊕_) (commₖ 60 b c) ∙ assocₖ 60 _ _ _) ∙ sym (assocₖ 60 _ _ _)

    linear : (x : E 51) (i j k l m n : Bool) →
      mix x i j k ⊕ mix x l m n ≡ mix x (i F.+ l) (j F.+ m) (k F.+ n)
    linear x i j k l m n = swap _ _ _ _
      ∙ cong₂ _⊕_ (MarkedRepresentative.split 60 (High.axis x) i l)
        (swap _ _ _ _ ∙ cong₂ _⊕_ (MarkedRepresentative.split 60 (l₂ x) j m)
          (MarkedRepresentative.split 60 (l₃ x) k n))

abstract
  sum : (z w : fst H₆₀) (x : E 51) →
    add 60 (standard z x) (standard w x) ≡ standard (z +ₕ∙ w) x
  sum z w x = linear x (fst χ₁ z) (fst χ₂ z) (fst χ₃ z) (fst χ₁ w) (fst χ₂ w) (fst χ₃ w)
    ∙ (λ i → mix x (pres· (snd χ₁) z w (~ i)) (pres· (snd χ₂) z w (~ i)) (pres· (snd χ₃) z w (~ i)))

  on-axis : (i : Bool) (x : E 51) → standard (Classes.On.In.class (K 51) 59 (High.C.term i)) x ≡
    High.C.term i x
  on-axis false x = cong (λ z → standard z x) (Classes.D.pointed 59 (K 51) (const∙ _ _)) ∙ neutral x
  on-axis true x = cong (λ z → standard z x)
    (Classes.D.pointed 59 (K 51) (symbol b₇ ∘∙ fromᵥ)) ∙ sym (letter b₇ x)
