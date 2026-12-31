{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsTerms where

-- Projecting the total mod-two cohomology action onto a positive
-- homogeneous piece. Out-of-degree words have a harmless interpretation.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import BinaryFrames using (Two)
open import SteenrodChains

private module SteenrodChainAction where
  -- Correctness of Steenrod multiplication with sparse coefficients.
  -- Neither the input nor the output is assumed to be in normal form.
  open import Cubical.Data.Nat using (ℕ; zero; suc)
  open import Cubical.Data.List using ([]; _∷_; _++_)
  open import Cubical.Data.Sum.Base using (inl; inr)
  open import HopfInvariantOne.Algebra.PrimaryAdem using (SquareAction)
  open import HopfInvariantOne.Algebra.AdemRewriting using
    (Combination; single; zero-sum; _⊞_; scan; bind; next-word)
  import HopfInvariantOne.Algebra.AdemRewritingSoundness as Adem
  open import BinaryChainEvaluation using (module Sum)
  open IsGroupHom

  module Action (V : AbGroup ℓ-zero) (op : SquareAction V) (two : Two V) where
    private module G = AbGroupStr (snd V)
    open SquareAction op using (Sq)
    open Adem.Construction V op using (evaluate; linear-sum; rewrite-law; sum-bind; sum-cong)

    concatenation : (w t : Word) (x : fst V) → evaluate (w ++ t) x ≡ evaluate w (evaluate t x)
    concatenation [] t x = refl
    concatenation (a ∷ w) t x = cong (fst (Sq a)) (concatenation w t x)

    plus : (w : Word) (x y : fst V) → evaluate w (x G.+ y) ≡ evaluate w x G.+ evaluate w y
    plus [] x y = refl
    plus (a ∷ w) x y = cong (fst (Sq a)) (plus w x y) ∙ pres· (snd (Sq a)) _ _

    unit : (w : Word) → evaluate w G.0g ≡ G.0g
    unit [] = refl
    unit (a ∷ w) = cong (fst (Sq a)) (unit w) ∙ pres1 (snd (Sq a))

    reduced : (m : ℕ) (w : Word) (x : fst V) →
      evaluate w x ≡ linear-sum (reduce m w) (λ t → evaluate t x)
    reduced zero w x = refl
    reduced (suc m) w x with scan w
    ... | inl _ = refl
    ... | inr r = rewrite-law r x
      ∙ cong (λ z → linear-sum z (λ k → evaluate (next-word r k) x)) (sym (correct r))
      ∙ sum-cong (branches r) _ _ (λ k → reduced m (next-word r k) x)
      ∙ sym (sum-bind (branches r) (λ k → reduce m (next-word r k)) (λ t → evaluate t x))

    module At (x : ℕ → fst V) where
      term : Key → fst V
      term (i # w) = evaluate w (x i)
      read = Sum.read V term

      merge-lemma : (i : ℕ) (z : Combination Word) (c : Chain) →
        read (merge i z c) ≡ linear-sum z (λ t → evaluate t (x i)) G.+ read c
      merge-lemma i zero-sum c = sym (G.+IdL _)
      merge-lemma i (single w) c = Sum.Parity.toggled V two term (i # w) c
      merge-lemma i (a ⊞ b) c = merge-lemma i a (merge i b c)
        ∙ cong (G._+_ _) (merge-lemma i b c) ∙ G.+Assoc _ _ _

      action : (m : ℕ) (w : Word) (c : Chain) → read (multiply m w c) ≡ evaluate w (read c)
      action m w [] = sym (unit w)
      action m w ((i # t) ∷ ts) = merge-lemma i (reduce m (w ++ t)) (multiply m w ts)
        ∙ cong₂ G._+_ (sym (reduced m (w ++ t) (x i)) ∙ concatenation w t (x i))
            (action m w ts) ∙ sym (plus w _ _)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-assoc; discreteℕ)
open import Cubical.Data.List using ([]; _∷_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (trivGroupHom; idGroupHom; compGroupHom; GroupEquiv→GroupHom; makeIsGroupHom)
import Cubical.Algebra.DirectSum.DirectSumHIT.Properties as DSP
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomRed; coHom≅coHomRed)
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
open import SteenrodBasisCoverage
open import BinaryChainEvaluation
open import AdamsContraction using (Family; family)
module Action = SteenrodChainAction
open IsGroupHom

H : Pointed₀ → ℕ → AbGroup ℓ-zero
H X d = coHomRedGr d ℤ/2 X

module At (X : Pointed₀) where
  module T = Total.Construction (typ X)
  module R = Reduced.At X
  module M = Adem.Construction (typ X)
  V = T.total
  private module Proj = DSP.DecIndec-BaseProperties ℕ discreteℕ T.H.Carrier T.H.structure

  abstract
    ordinary : (n : ℕ) → Two (T.groups n)
    ordinary n = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (funExt λ x → +ₖ≡id-ℤ/2 n (f x))

    two : Two V
    two = T.H.hom-agreement V (addGroupHom V V idGroupHom idGroupHom) trivGroupHom
      (λ n x → sym (pres· (snd (T.ι-hom n)) x x) ∙ cong (T.ι n) (ordinary n x) ∙ T.ι-zero n)

    red-two : (d : ℕ) → Two (H X d)
    red-two d x = R.faithful d _ _ (pres· (snd (R.embed d)) x x
      ∙ two _ ∙ sym (pres1 (snd (R.embed d))))

  project : (d : ℕ) → AbGroupHom V (H X (suc d))
  project d = compGroupHom (Proj.πₖ (suc d) , makeIsGroupHom (λ _ _ → refl))
    (GroupEquiv→GroupHom (coHom≅coHomRed d ℤ/2 X))

  abstract
    retract : (d : ℕ) (x : fst (H X (suc d))) → fst (project d) (fst (R.embed (suc d)) x) ≡ x
    retract d x = cong (fst (fst e)) (Proj.πₖ-id {k = suc d} (fst (R.forget-hom (suc d)) x))
      ∙ secEq (fst e) x
      where
      e : AbGroupEquiv (T.groups (suc d)) (H X (suc d))
      e = coHom≅coHomRed d ℤ/2 X

  module A = Action.Action V M.action two

  -- An arbitrary homogeneous word, read with a specified output degree.
  abstract
    evaluate : (d m : ℕ) (w : Word) (x : fst (H X m)) → Reduced.output m w ≡ suc d →
      fst (R.embed (suc d)) (fst (project d) (R.Words.evaluate w (fst (R.embed m) x)))
        ≡ R.Words.evaluate w (fst (R.embed m) x)
    evaluate d m w x p = cong (fst i) (cong (fst (project d)) (sym path) ∙ retract d y) ∙ path
      where
      y : fst (H X (suc d))
      y = subst (λ q → fst (H X q)) p (R.reduced-word m w x)
      i : AbGroupHom (H X (suc d)) V
      i = R.embed (suc d)
      path : fst i y ≡ R.Words.evaluate w (fst (R.embed m) x)
      path = sym (λ j → fst (R.embed (p j))
        (subst-filler (λ q → fst (H X q)) p (R.reduced-word m w x) j)) ∙ R.word-agrees m w x

  module Classes (P : Profile) (b : ℕ)
    (x : (i : ℕ) → fst (H X (suc b + shift P i))) where
    point : ℕ → fst V
    point i = fst (R.embed (suc b + shift P i)) (x i)
    module Full = A.At point

    term : (u : ℕ) → Key → fst (H X (suc b + u))
    term u t = fst (project (b + u)) (Full.term t)
    expression : (u : ℕ) → Chain → fst (H X (suc b + u))
    expression u = Sum.read (H X (suc b + u)) (term u)
    strand : (u : ℕ) → Family P u
    strand u = family (H X (suc b + u)) (red-two _) (term u)

    abstract
      projected : (u : ℕ) (l : Chain) → fst (project (b + u)) (Full.read l) ≡ expression u l
      projected u l = hom (project (b + u)) Full.term l

      actual : (u : ℕ) (t : Key) → weight P t ≡ u →
        fst (R.embed (suc b + u)) (term u t) ≡ Full.term t
      actual u (i # w) p = evaluate (b + u) _ w (x i)
        (Stable.output-degree _ w ∙ sym (+-assoc (suc b) (shift P i) (degree w))
          ∙ cong (suc b +_) p)

      homogeneous : (u : ℕ) (l : Chain) → True (all (good P u) l) →
        fst (R.embed (suc b + u)) (expression u l) ≡ Full.read l
      homogeneous u l p = hom (R.embed (suc b + u)) (term u) l
        ∙ Sum.on V _ _ (good P u) (λ t g → actual u t (snd (valid P u t g))) l p
