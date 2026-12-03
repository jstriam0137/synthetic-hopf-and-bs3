{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayEndpointDetection where

-- An arbitrary Boolean coloring of the vertices yields a genuine
-- linear functional on the actual E₁ group. It detects saturated
-- monomials and annihilates every incoming d₁. A saturated d₁-cycle
-- therefore gives a nonzero class in the actual E₂ image quotient.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as D
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as O
import HopfInvariantOne.Algebra.MayFirstDifferentialBasis as Matrix
import HopfInvariantOne.Algebra.AtomicEndpointScores as Scores
import HopfInvariantOne.Algebra.AtomicEdgeGradings as G
import HopfInvariantOne.Algebra.AtomicEdgeSplitting as Cut
import HopfInvariantOne.Algebra.CheckedWordSums as Sum
import HopfInvariantOne.Algebra.ScalarIndicator as Indicator

module Construction (d p n : ℕ) (f : ℕ → ℕ) (bit : (i : ℕ) → f i ≤ 1) where
  private
    k = suc p
    u = suc n
    v = suc u
    module W = Scores.Construction d f bit
    module A = May.InDegree.Associated d
    TargetIndex = Tri.Construction.Index d p u
    P : TargetIndex → Type₀
    P a = W.Saturated v (a .fst)
    module χ = Indicator.Construction TargetIndex P (λ a → W.decide v (a .fst))
    module S = O.Construction d k n
    module T = O.Construction d p u
    eₛ = Tri.Construction.equivalence d k n
    eₜ = Tri.Construction.equivalence d p u
    terms = Matrix.Construction.terms d p n
    d₁ = D.InDegree.d₁ d k n
    module Q = E₂.InDegree.Page d p n

  read : AbGroupHom (A.FirstPagePositive k u) AC.Scalars
  read = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv eₜ)) χ.evaluate
  private
    on-target : (z : T.Checked) → read .fst (T.class z) ≡ χ.evaluate .fst (Tri.Construction.Basis.basis d p u (T.numeric z) .fst true)
    on-target z = cong (read .fst) (sym (T.on-ordered z)) ∙ cong (χ.evaluate .fst) (retEq (eₜ .fst) _)
  detects : (z : T.Checked) → W.Saturated v (W.count v (z .fst)) → read .fst (T.class z) ≡ true
  detects z sat = on-target z ∙ χ.included (T.numeric z) sat
  misses : (z : T.Checked) → ¬ W.Saturated v (W.count v (z .fst)) → read .fst (T.class z) ≡ false
  misses z no-sat = on-target z ∙ χ.excluded (T.numeric z) no-sat

  private
    sum-zero : {xs : List T.Checked} → G.Each (λ z → ¬ W.Saturated v (W.count v (z .fst))) xs
      → Cut.total AC.Scalars (λ z → read .fst (T.class z)) xs ≡ false
    sum-zero G.nil = refl
    sum-zero (G.cons {a} absent tail) = cong₂ (AbGroupStr._+_ (AC.Scalars .snd)) (misses a absent) (sum-zero tail)
    column-zero : (c : S.Checked) → read .fst (d₁ .fst (S.class c)) ≡ false
    column-zero c = cong (read .fst) (Matrix.Construction.d₁-ordered d p n c)
      ∙ Sum.hom-total (A.FirstPagePositive k u) AC.Scalars read T.class (terms c)
      ∙ sum-zero (W.all-cuts-miss k u c)
    incoming = compGroupHom d₁ read
    counted = compGroupHom (GroupEquiv→GroupHom eₛ) incoming
    counted-zero : (x : Tri.Construction.Basis.Total d k n .fst) → counted .fst x ≡ false
    counted-zero = Tri.Construction.Basis.hom-agreement d k n AC.Scalars counted trivGroupHom on-scalar
      where
      on-scalar : (a : Tri.Construction.Index d k n) (b : Bool)
        → counted .fst (Tri.Construction.Basis.basis d k n a .fst b) ≡ false
      on-scalar a false = cong (counted .fst) (IsGroupHom.pres1 (Tri.Construction.Basis.basis d k n a .snd)) ∙ IsGroupHom.pres1 (counted .snd)
      on-scalar a true = cong (incoming .fst) (S.on-canonical a) ∙ column-zero (S.canonical a)

  kills-boundaries : (x : A.FirstPagePositive (suc k) n .fst) → read .fst (d₁ .fst x) ≡ false
  kills-boundaries x = cong (incoming .fst) (sym (secEq (eₛ .fst) x)) ∙ counted-zero (invEq (eₛ .fst) x)

  class-nonzero : (z : Q.Cycles .fst) → read .fst (z .fst) ≡ true → Q.class z ≡ Q.Hg.0g → ⊥
  class-nonzero z detected zero-class = PT.rec isProp⊥
    (λ { (a , boundary) → false≢true (sym (kills-boundaries a) ∙ cong (read .fst) (cong fst boundary) ∙ detected) })
    (Q.class-zero→image z zero-class)
