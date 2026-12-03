{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.FilteredLeadingReduction where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as Split
import HopfInvariantOne.Algebra.MayBigradedSlices as Slices
import HopfInvariantOne.Algebra.MilnorBigraded as BG

-- A zero E₁ leading class lowers a cochain modulo an explicit cobar
-- boundary. This also applies to a primitive with a nonzero prescribed
-- differential, provided that differential lies one May weight lower.
module At (d p n : ℕ) where
  private
    w = suc p
    k = suc n
    module F = May.InDegree.Filtration d
    module A = May.InDegree.Associated d
    module H = A.Cohomology w n
    module G = AbGroupStr (BG.N d k .snd)
    module V = AbGroupStr (BG.N d (suc k) .snd)
    module M = AbGroupStr (F.Filtered w k .snd)
    module Q = A.Quotient.Qg w k
    project = A.Quotient.classHom w k

  module On (x : F.Filtered w k .fst) (z : F.Filtered p (suc k) .fst)
    (dx : BG.d d k .fst (x .fst) ≡ z .fst) where
    cycle : H.Cycles .fst
    cycle = project .fst x , A.d-on-class w k x ∙ A.Quotient.image→class-zero w (suc k)
      (F.d w k .fst x) PT.∣ z , kerGroup≡ (F.discard w (suc k)) (sym dx) ∣₁
    leading = H.class cycle

    Corrected = Σ[ y ∈ F.Filtered p k .fst ] Σ[ b ∈ BG.N d n .fst ]
      (y .fst ≡ x .fst G.- BG.d d n .fst b)

    lower : leading ≡ H.Hg.0g → PT.∥ Corrected ∥₁
    lower h = PT.rec PT.squash₁ remove (H.class-zero→image cycle h)
      where
      remove : Σ[ a ∈ A.Gr w n .fst ] (H.boundaryHom .fst a ≡ cycle) → PT.∥ Corrected ∥₁
      remove (a , equal) = PT.map (λ { (y , eq) → y , b .fst , cong fst eq })
        (A.Quotient.class-zero→image w k (x M.- db) drops)
        where
        b = Split.InDegree.AtWeight.section d p n .fst a
        db = F.d w n .fst b
        shadow : project .fst db ≡ project .fst x
        shadow = sym (A.d-on-class w n b)
          ∙ cong (A.d w n .fst) (Slices.Positive.Result.section-project d p n a) ∙ cong fst equal
        drops : project .fst (x M.- db) ≡ Q.0g
        drops = IsGroupHom.pres· (project .snd) x (M.- db)
          ∙ cong (Q._+_ (project .fst x)) (IsGroupHom.presinv (project .snd) db ∙ cong (Q.-_) shadow)
          ∙ Q.+InvR (project .fst x)

    boundary-preserved : (r : Corrected) → BG.d d k .fst (r .fst .fst) ≡ z .fst
    boundary-preserved (y , b , eq) = cong (BG.d d k .fst) eq
      ∙ IsGroupHom.pres· (BG.d d k .snd) (x .fst) (G.- BG.d d n .fst b)
      ∙ cong (V._+_ (BG.d d k .fst (x .fst)))
          (IsGroupHom.presinv (BG.d d k .snd) (BG.d d n .fst b)
            ∙ cong (V.-_) (BG.d-squared d n b) ∙ GroupTheory.inv1g (AbGroup→Group (BG.N d (suc k))))
      ∙ V.+IdR _ ∙ dx
