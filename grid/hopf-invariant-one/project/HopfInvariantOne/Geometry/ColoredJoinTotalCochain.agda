{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ColoredJoinTotalCochain where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to real; inr to extra)
import Cubical.Data.FinData.Base as F
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence using (Label; delete)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps
open import HopfInvariantOne.Geometry.ColoredJoinCochain
import HopfInvariantOne.Geometry.ColoredJoinCochainIncidence as I
import HopfInvariantOne.Geometry.ColoredJoinCochainMissing as M
import HopfInvariantOne.Geometry.ColoredJoinSimplexOrientation as O
import HopfInvariantOne.Geometry.ColoredJoinTotalBoundary as T
import HopfInvariantOne.Geometry.CofiberCounit as C

-- One coefficient varying over the entire family of path fibers.
module At (B : Type₀) (ps : B → Colors) (s : ℕ) (u : (b : B) → Face (ps b) s)
  (Z : Pointed₀) (φ : (b : B) → parameter (ps b) s (u b) → typ (Loops s Z)) where
  Total : ℕ → Type₀
  Total n = Σ[ b ∈ B ] Stage (skeleton (ps b)) n
  arrow : plus (Total s) →∙ plus (Total (suc s))
  arrow = T.adjoin-map λ { (b , x) → b , step (skeleton (ps b)) s x }
  module Arrow = C.PointedArrow arrow

  fiber : (b : B) → Relative (skeleton (ps b)) s Z
  fiber b = coordinate (ps b) s (u b) Z (φ b)
  v : plus (Total (suc s)) →∙ Z
  v .fst (real (b , x)) = value (fiber b) x
  v .fst (extra tt) = pt Z
  v .snd = refl
  contraction : v ∘∙ arrow ≡ const∙ _ _
  contraction = ΣPathP (funExt shrink , sym (rUnit refl))
    where
    shrink : (x : _) → v .fst (arrow .fst x) ≡ pt Z
    shrink (real (b , x)) = sym (null (fiber b) x)
    shrink (extra tt) = refl

  total : Arrow.Cofiber →∙ Z
  total = Arrow.specified-extension v contraction
  quotient-value : total ∘∙ Arrow.quotient ≡ v
  quotient-value = Arrow.specified-extension-codomain v contraction

  module Read (U : Type₀) (base : U → B) (l : (x : U) → Label (ps (base x)) (suc s)) where
    module Cell = T.At B ps s U base l
    restriction : plus (U × boundary (pair (suc s))) →∙ Z
    restriction = total ∘∙ (Arrow.quotient ∘∙ Cell.A)
    actual : restriction ≡ v ∘∙ Cell.A
    actual = sym (∘∙-assoc total Arrow.quotient Cell.A) ∙ cong (_∘∙ Cell.A) quotient-value

    private
      one : (x : U) (i : F.Fin (suc (suc s))) (w : Face (ps (base x)) s)
        (f : parameter (ps (base x)) s w → typ (Loops s Z))
        (e : w ≡ delete (ps (base x)) s i (l x) .fst) (a : boundary (pair (suc s))) →
        value (coordinate (ps (base x)) s w Z f) (attach (attachment (ps (base x)) (suc s) (l x)) a)
        ≡ I.evaluate s i Z (f (subst (parameter (ps (base x)) s) (sym e)
          (delete (ps (base x)) s i (l x) .snd))) (O.orientation s i .fst a)
      one x i w f e a = J motive start (sym e) f
        where
        colors = ps (base x)
        z = delete colors s i (l x) .snd
        mote = O.orientation s i .fst a
        motive : (j : Face colors s) → delete colors s i (l x) .fst ≡ j → Type₀
        motive j p = (g : parameter colors s j → typ (Loops s Z)) →
          value (coordinate colors s j Z g) (attach (attachment colors (suc s) (l x)) a)
          ≡ I.evaluate s i Z (g (subst (parameter colors s) p z)) mote
        start : motive (delete colors s i (l x) .fst) refl
        start g = I.reads colors s i (l x) Z g a ∙ cong (λ w → I.evaluate s i Z (g w) mote) (sym (transportRefl z))

    module Hit (i : F.Fin (suc (suc s))) (same : (x : U) → u (base x) ≡ delete (ps (base x)) s i (l x) .fst) where
      pulled : U → typ (Loops s Z)
      pulled x = φ (base x) (subst (parameter (ps (base x)) s) (sym (same x)) (delete (ps (base x)) s i (l x) .snd))
      eval : plus (U × boundary (pair (suc s))) →∙ Z
      eval .fst (real (x , a)) = I.evaluate s i Z (pulled x) (O.orientation s i .fst a)
      eval .fst (extra tt) = pt Z
      eval .snd = refl
      reads : restriction ≡ eval
      reads = actual ∙ ΣPathP (funExt (λ { (real (x , a)) → one x i (u (base x)) (φ (base x)) (same x) a ;
                    (extra tt) → refl }) , sym (rUnit refl))

    module Miss (miss : (x : U) → M.Miss (ps (base x)) s (u (base x)) (l x)) where
      zero : restriction ≡ const∙ _ _
      zero = actual ∙ ΣPathP (funExt (λ { (real (x , a)) → M.vanish (ps (base x)) s (u (base x))
                    (l x) Z (φ (base x)) (miss x) a ; (extra tt) → refl }) , sym (rUnit refl))
