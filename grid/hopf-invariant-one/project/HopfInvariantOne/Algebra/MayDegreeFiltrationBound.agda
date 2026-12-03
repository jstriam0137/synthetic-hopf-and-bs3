{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayDegreeFiltrationBound where

-- A uniform finite upper bound on the actual normalized May filtration
-- in internal degree d.  It is proved via the existing monomial weight,
-- grading, polynomial selector, and actual associated-graded quotient.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
  using (_≤_; _<_; ≤-refl; ≤-trans; ≤-+-≤; suc-≤-suc; pred-≤-pred;
    isProp≤; ¬-<-zero)
open import Cubical.Data.Bool.Base using (Bool; false; true; not; _and_)
open import Cubical.Data.Bool.Properties using (false≢true)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupHom≡; makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.FreeComMonoids.Base as FCM
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.MayBinaryRectangleDegree as RectangleDegree
import HopfInvariantOne.Algebra.MilnorInternalGrading as Internal
import HopfInvariantOne.Algebra.MayFiltration as May
import HopfInvariantOne.Algebra.PolynomialDiagonal as Diagonal
import HopfInvariantOne.Algebra.MilnorBigraded as Chain
import HopfInvariantOne.Algebra.MayBigraded as FilteredMay
import HopfInvariantOne.Serre.HomologyEquivalence as Homology

private
  disjoint : (a b : Bool) → (a ≡ true → b ≡ true) → not b and a ≡ false
  disjoint false false p = refl
  disjoint false true p = refl
  disjoint true false p = Empty.rec (false≢true (p refl))
  disjoint true true p = refl

module AtArity (n : ℕ) where
  module W = Weight.Construction n
  module G = Internal.At n
  module F = May.Construction n
  module D = Diagonal.Construction W.Variable

  generator-weight≤degree : (v : W.Variable) → W.cost v ≤ G.cost v
  generator-weight≤degree v = suc-≤-suc
    (≤-+-≤ (RectangleDegree.index-below-xiDegree (v .snd))
           (RectangleDegree.index-below-xiDegree (v .snd)))

  weight≤degree : (m : W.M.Monomial) → W.weight m ≤ G.G.degree m
  weight≤degree = FCM.ElimProp.f {B = λ m → W.weight m ≤ G.G.degree m} isProp≤
    (λ v → subst (_≤ G.cost v) (sym (W.weight-generator v)) (generator-weight≤degree v))
    ≤-refl
    (λ {x} {y} first second → ≤-trans (W.weight-product x y) (≤-+-≤ first second))

  private
    excluded : (d p : ℕ) → d ≤ p → (m : W.M.Monomial)
      → not (F.within p m) and G.G.in-degree d m ≡ false
    excluded d p bound m = disjoint (G.G.in-degree d m) (F.within p m)
      (λ selected → F.within-complete p m (≤-trans
        (subst (W.weight m ≤_) (G.G.in-degree-sound d m selected) (weight≤degree m)) bound))

  -- This works for genuine polynomial sums, not only for monomial representatives.
  homogeneous-discard-zero : (d p : ℕ) → d ≤ p → (x : G.G.Homogeneous d .fst)
    → F.Level.discard p .fst (x .fst) ≡ F.R.0r
  homogeneous-discard-zero d p bound x =
    cong (F.Level.discard p .fst) (sym (G.G.Level.fixed d x))
    ∙ D.select-compose (λ m → not (F.within p m)) (G.G.in-degree d) (x .fst)
    ∙ D.select-cong (λ m → not (F.within p m) and G.G.in-degree d m)
        (λ _ → false) (excluded d p bound) (x .fst)
    ∙ cong F.P.decode (F.S.S.select-none (F.P.encode .fst (x .fst)))

module InDegree (d : ℕ) where
  module F = FilteredMay.InDegree.Filtration d
  module A = FilteredMay.InDegree.Associated d

  entire : (p : ℕ) → d ≤ p → (n : ℕ) → AbGroupHom (Chain.N d n) (F.Filtered p n)
  entire p bound n .fst x = x , AtArity.homogeneous-discard-zero n d p bound
    (Chain.asHomogeneous d n .fst x)
  entire p bound n .snd = makeIsGroupHom λ x y → kerGroup≡ (F.discard p n) refl

  inclusion-equivalence : (p : ℕ) → d ≤ p → (n : ℕ)
    → AbGroupEquiv (F.Filtered p n) (Chain.N d n)
  inclusion-equivalence p bound n .fst = isoToEquiv (iso
    (F.include p n .fst) (entire p bound n .fst) (λ _ → refl)
    (λ _ → kerGroup≡ (F.discard p n) refl))
  inclusion-equivalence p bound n .snd = F.include p n .snd

  -- In particular the inclusion F_d N_d → N_d itself is the equivalence.
  cutoff-equivalence : (n : ℕ) → AbGroupEquiv (F.Filtered d n) (Chain.N d n)
  cutoff-equivalence = inclusion-equivalence d ≤-refl

  entire-d : (p : ℕ) (bound : d ≤ p) (n : ℕ)
    → compGroupHom (Chain.d d n) (entire p bound (suc n))
      ≡ compGroupHom (entire p bound n) (F.d p n)
  entire-d p bound n = GroupHom≡ (funExt (λ _ → kerGroup≡ (F.discard p (suc n)) refl))

  -- Every class in F_(p+1)/F_p is represented by an actual image from
  -- F_p once d≤p.  This uses the genuine image quotient, not just a
  -- numerical argument about its index.
  graded-vanishes-above : (p n : ℕ) → d < p → isContr (A.Gr p n .fst)
  graded-vanishes-above zero n above = Empty.rec (¬-<-zero above)
  graded-vanishes-above (suc p) n above = A.Quotient.Qg.0g (suc p) n ,
    SQ.elimProp (λ _ → A.Quotient.Qg.is-set (suc p) n _ _)
      (λ x → sym (A.Quotient.image→class-zero (suc p) n x PT.∣
        entire p (pred-≤-pred above) n .fst (x .fst) , kerGroup≡ (F.discard (suc p) n) refl ∣₁))

  first-page-vanishes-above : (p n : ℕ) → d < p → isContr (A.FirstPagePositive p n .fst)
  first-page-vanishes-above p n above = Homology.middle-contractible (A.complex p n)
    (graded-vanishes-above p (suc n) above)
