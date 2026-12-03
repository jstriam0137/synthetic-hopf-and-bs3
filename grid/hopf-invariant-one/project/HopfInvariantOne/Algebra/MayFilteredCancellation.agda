{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayFilteredCancellation where

-- Eliminate a zero E₂ leading class of the original filtered
-- normalized Milnor complex. The output is a strictly lower actual
-- representative modulo the differential of two explicitly bounded
-- cochains. All choices are eliminated only into mere existence.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedSlices as Slice
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as D
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.MilnorBigraded as BG

private
  map-minus : {L J : AbGroup ℓ-zero} (f : AbGroupHom L J) (x y : L .fst)
    → f .fst (AbGroupStr._-_ (L .snd) x y) ≡ AbGroupStr._-_ (J .snd) (f .fst x) (f .fst y)
  map-minus {L} {J} f x y = IsGroupHom.pres· (f .snd) x (AbGroupStr.-_ (L .snd) y)
    ∙ cong (AbGroupStr._+_ (J .snd) (f .fst x)) (IsGroupHom.presinv (f .snd) y)

module Construction (d p n : ℕ) where
  private
    k = suc p
    u = suc n
    v = suc u
    module F = May.InDegree.Filtration d
    module A = May.InDegree.Associated d
    module T = D.InDegree d
    module Q = E₂.InDegree.Page d p n
    module G = AbGroupStr (BG.N d v .snd)
    module B = AbGroupStr (F.Filtered k v .snd)

  Corrected : (x : F.Filtered k v .fst) → Type₀
  Corrected x = PT.∥ Σ[ c₁ ∈ F.Filtered (suc k) u .fst ] Σ[ c₀ ∈ F.Filtered k u .fst ]
    Σ[ y ∈ F.Filtered p v .fst ] (y .fst ≡ ((x .fst G.- BG.d d u .fst (c₁ .fst)) G.- BG.d d u .fst (c₀ .fst))) ∥₁

  private
    -- A representative whose leading component is a d₀-cycle has
    -- actual differential in the next lower filtration.
    first-correction : (z : A.Cohomology.Cycles (suc k) n .fst)
      → (T.AtWeight.connecting k u .fst (z .fst)) .fst
        ≡ BG.d d u .fst ((T.AtWeight.section k u .fst (z .fst)) .fst)
    first-correction z = cong fst (T.AtWeight.connecting-image k u (z .fst)
      ∙ cong (AbGroupStr._+_ (F.Filtered (suc k) v .snd) _)
        (cong (T.AtWeight.section k v .fst) (z .snd) ∙ IsGroupHom.pres1 (T.AtWeight.section k v .snd))
      ∙ AbGroupStr.+IdR (F.Filtered (suc k) v .snd) _)

    lift-top : (b : A.Gr k u .fst)
      → A.Quotient.class k v (F.d k u .fst (T.AtWeight.section p u .fst b)) ≡ A.d k u .fst b
    lift-top b = sym (A.d-on-class k u (T.AtWeight.section p u .fst b))
      ∙ cong (A.d k u .fst) (Slice.Positive.Result.section-project d p u b)

  eliminate : (x : F.Filtered k v .fst)
    (z : A.Cohomology.Cycles k u .fst)
    (represents : z .fst ≡ A.Quotient.class k v x)
    (cycle : Q.Cycles .fst) (leading : cycle .fst ≡ A.Cohomology.class k u z)
    → Q.class cycle ≡ Q.Hg.0g → Corrected x
  eliminate x z represents cycle leading zero-class = PT.rec PT.squash₁ from-e₁
    (Q.class-zero→image cycle zero-class)
    where
    reduce-source : (w : A.Cohomology.Cycles (suc k) n .fst)
      → A.Cohomology.class k u (T.Induced.onCycles k n w) ≡ A.Cohomology.class k u z → Corrected x
    reduce-source w same = PT.rec PT.squash₁ from-d₀
      (A.Cohomology.Quotient.class-equality→relation k u z (T.Induced.onCycles k n w) (sym same))
      where
      y₁ = T.AtWeight.section k u .fst (w .fst)
      d₁y = T.AtWeight.connecting k u .fst (w .fst)
      from-d₀ : Σ[ b ∈ A.Gr k u .fst ] (A.Cohomology.boundaryHom k u .fst b
        ≡ A.Cohomology.Zg._-_ k u z (T.Induced.onCycles k n w)) → Corrected x
      from-d₀ (b , same₀) = PT.map finish (A.Quotient.class-equality→relation k v (x B.- d₁y) dc₀ leading-equal)
        where
        c₀ = T.AtWeight.section p u .fst b
        dc₀ = F.d k u .fst c₀
        qh = A.Quotient.classHom k v
        leading-equal : qh .fst (x B.- d₁y) ≡ qh .fst dc₀
        leading-equal = map-minus qh x d₁y
          ∙ cong (λ t → A.Quotient.Qg._-_ k v t (qh .fst d₁y)) (sym represents)
          ∙ sym (cong fst same₀) ∙ sym (lift-top b)
        finish : Σ[ y ∈ F.Filtered p v .fst ] (A.lowerInclusion k v .fst y ≡ (x B.- d₁y) B.- dc₀)
          → Σ[ a ∈ F.Filtered (suc k) u .fst ] Σ[ c ∈ F.Filtered k u .fst ] Σ[ y ∈ F.Filtered p v .fst ]
            (y .fst ≡ ((x .fst G.- BG.d d u .fst (a .fst)) G.- BG.d d u .fst (c .fst)))
        finish (y , eq) = y₁ , c₀ , y , (cong fst eq
          ∙ cong (λ t → (x .fst G.- t) G.- BG.d d u .fst (c₀ .fst)) (first-correction w))

    from-e₁ : Σ[ a ∈ A.FirstPagePositive (suc k) n .fst ] (Q.boundaryHom .fst a ≡ cycle) → Corrected x
    from-e₁ (a , boundary) = PT.rec PT.squash₁
      (λ { (w , eq) → reduce-source w (cong (T.d₁ k n .fst) eq ∙ cong fst boundary ∙ leading) })
      (A.Cohomology.class-surjective (suc k) n a)
