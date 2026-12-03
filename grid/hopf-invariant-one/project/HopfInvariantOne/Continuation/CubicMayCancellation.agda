{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CubicMayCancellation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Continuation.FilteredLeadingReduction as Red

private
  subtract : {A B : AbGroup ℓ-zero} (f : AbGroupHom A B) (a b : A .fst)
    → f .fst (AbGroupStr._-_ (A .snd) a b) ≡ AbGroupStr._-_ (B .snd) (f .fst a) (f .fst b)
  subtract {A} {B} f a b = IsGroupHom.pres· (f .snd) a (AbGroupStr.-_ (A .snd) b)
    ∙ cong (AbGroupStr._+_ (B .snd) (f .fst a)) (IsGroupHom.presinv (f .snd) b)

module At (d : ℕ) where
  private
    module F = May.InDegree.Filtration d
    module A = May.InDegree.Associated d
    module H = A.Cohomology 6 1
    module M = AbGroupStr (F.Filtered 6 2 .snd)
    module B = AbGroupStr (BG.N d 3 .snd)
    module Z = AbGroupStr (F.Filtered 5 3 .snd)
    δ = BG.d d 2
    project = A.Quotient.classHom 6 2
    module R = Red.At d 5 1 using (module On)
  Fills : ℕ → F.Filtered 5 3 .fst → Type₀
  Fills k z = Σ[ v ∈ F.Filtered k 2 .fst ] δ .fst (v .fst) ≡ z .fst
  RankOne = (a b : H.Homology .fst) → ¬ (b ≡ H.Hg.0g) → (a ≡ H.Hg.0g) ⊎ (a ≡ b)
  module For (z : F.Filtered 5 3 .fst) (impossible : ¬ Fills 5 z) (rank-one : RankOne) where
    module On (x : F.Filtered 6 2 .fst) (dx : δ .fst (x .fst) ≡ B.0g) where
      private module X = R.On x Z.0g dx using (cycle; leading)
      module With (known : Fills 6 z) where
        private
          u = known .fst
          du = known .snd
          module U = R.On u z du
          nonzero : ¬ (U.leading ≡ H.Hg.0g)
          nonzero e = PT.rec isProp⊥ (λ r → impossible (r .fst , U.boundary-preserved r)) (U.lower e)
          difference : F.Filtered 6 2 .fst
          difference = u M.- x
          boundary : δ .fst (difference .fst) ≡ z .fst
          boundary = subtract {A = BG.N d 2} {B = BG.N d 3} δ (u .fst) (x .fst) ∙ cong₂ B._-_ du dx
            ∙ cong (B._+_ (z .fst)) (GroupTheory.inv1g (AbGroup→Group (BG.N d 3))) ∙ B.+IdR _
          module D = R.On difference z boundary
          subtract-leading : D.leading ≡ U.leading H.Hg.- X.leading
          subtract-leading = cong H.class (H.cycle≡ {x = D.cycle} {y = U.cycle H.Zg.- X.cycle}
              (subtract {A = F.Filtered 6 2} {B = A.Gr 6 2} project u x)) ∙ subtract {A = H.Cycles} {B = H.Homology} H.classHom U.cycle X.cycle
          different : ¬ (X.leading ≡ U.leading)
          different same = PT.rec isProp⊥ (λ r → impossible (r .fst , D.boundary-preserved r))
            (D.lower (subtract-leading ∙ cong (H.Hg._-_ U.leading) same ∙ H.Hg.+InvR U.leading))
        zero : X.leading ≡ H.Hg.0g
        zero = choose (rank-one X.leading U.leading nonzero)
          where
          choose : (X.leading ≡ H.Hg.0g) ⊎ (X.leading ≡ U.leading) → X.leading ≡ H.Hg.0g
          choose (inl p) = p
          choose (inr p) = Empty.rec (different p)
      zero : PT.∥ Fills 6 z ∥₁ → X.leading ≡ H.Hg.0g
      zero = PT.rec (H.Hg.is-set _ _) With.zero
