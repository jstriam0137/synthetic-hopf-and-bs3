{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.FilteredCycleDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayDegreeFiltrationBound as Bound
import HopfInvariantOne.Algebra.MayWeightZero as Zero
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Continuation.FilteredLeadingReduction as Red

module At (d n : ℕ) where
  private
    k = suc n
    v = suc k
  module A = May.InDegree.Associated d
  module F = May.InDegree.Filtration d
  module H = BG.Cohomology d n
  complex : ℕ → HC.ShortComplex ℓ-zero
  complex p .HC.ShortComplex.Incoming = F.Filtered p n
  complex p .HC.ShortComplex.Middle = F.Filtered p k
  complex p .HC.ShortComplex.Outgoing = F.Filtered p v
  complex p .HC.ShortComplex.incoming = F.d p n
  complex p .HC.ShortComplex.outgoing = F.d p k
  complex p .HC.ShortComplex.square-zero = F.d-squared p n
  module K (p : ℕ) = HC.Construction (complex p)

  underlying : (p : ℕ) → AbGroupHom (K.Cycles p) H.Cycles
  underlying p .fst x = x .fst .fst , cong fst (x .snd)
  underlying p .snd = makeIsGroupHom λ _ _ → H.cycle≡ refl
  actual : (p : ℕ) → AbGroupHom (K.Cycles p) H.Homology
  actual p = compGroupHom (underlying p) H.classHom

  graded : (p : ℕ) → AbGroupHom (K.Cycles p) (A.Cohomology.Cycles p n)
  graded p .fst x = A.Quotient.class p k (x .fst) , cong (A.Quotient.class p v) (x .snd)
  graded p .snd = makeIsGroupHom λ _ _ → A.Cohomology.cycle≡ p n refl
  leading : (p : ℕ) → AbGroupHom (K.Cycles p) (A.FirstPagePositive p n)
  leading p = compGroupHom (graded p) (A.Cohomology.classHom p n)

  module Step (p : ℕ) (x : K.Cycles (suc p) .fst) where
    private
      w = suc p
      module D = Red.At.On d p n (x .fst) (AbGroupStr.0g (F.Filtered p v .snd)) (cong fst (x .snd))
      original = underlying w .fst x
    same-leading : leading w .fst x ≡ D.leading
    same-leading = cong (A.Cohomology.class w n) (A.Cohomology.cycle≡ w n refl)
    reduce : leading w .fst x ≡ A.Cohomology.Hg.0g w n →
      PT.∥ Σ[ y ∈ K.Cycles p .fst ] (actual w .fst x ≡ actual p .fst y) ∥₁
    reduce h = PT.map choose (D.lower (sym same-leading ∙ h))
      where
      choose : (r : D.Corrected) → Σ[ y ∈ K.Cycles p .fst ] (actual w .fst x ≡ actual p .fst y)
      choose r = y , sym (cong H.class (H.cycle≡ {x = underlying p .fst y} {y = corrected} (r .snd .snd))
        ∙ IsGroupHom.pres· (H.classHom .snd) original (H.Zg.- boundary)
        ∙ cong (H.Hg._+_ (H.class original)) (IsGroupHom.presinv (H.classHom .snd) boundary
          ∙ cong H.Hg.-_ exact ∙ GroupTheory.inv1g (AbGroup→Group H.Homology)) ∙ H.Hg.+IdR _)
        where
        y : K.Cycles p .fst
        y = r .fst , kerGroup≡ (F.discard p v) (D.boundary-preserved r)
        b = r .snd .fst
        boundary = H.boundaryHom .fst b
        corrected = original H.Zg.- boundary
        exact = H.image→class-zero boundary PT.∣ b , refl ∣₁

  Trivial : ℕ → Type₀
  Trivial p = (x : K.Cycles p .fst) → actual p .fst x ≡ H.Hg.0g
  descend : (p : ℕ) → Trivial p → (x : K.Cycles (suc p) .fst) →
    leading (suc p) .fst x ≡ A.Cohomology.Hg.0g (suc p) n → actual (suc p) .fst x ≡ H.Hg.0g
  descend p low x h = PT.rec (H.Hg.is-set _ _) (λ { (y , eq) → eq ∙ low y }) (Step.reduce p x h)

  zero-weight : Trivial 0
  zero-weight x = cong H.class (H.cycle≡ (cong fst (Zero.InDegree.filtered-zero d n (x .fst))))
    ∙ IsGroupHom.pres1 (H.classHom .snd)

  all-classes : Trivial d → isContr (H.Homology .fst)
  all-classes low = H.Hg.0g , λ c → PT.rec (H.Hg.is-set _ _)
    (λ { (z , e) → represents z ∙ e }) (H.class-surjective c)
    where
    represents : (z : H.Cycles .fst) → H.Hg.0g ≡ H.class z
    represents z = sym (low x) ∙ cong H.class (H.cycle≡ {x = underlying d .fst x} {y = z} refl)
      where
      x : K.Cycles d .fst
      x = Bound.InDegree.entire d d ≤-refl k .fst (z .fst) , kerGroup≡ (F.discard d v) (z .snd)
