{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableSquareExpressionTerms where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Red
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq

module At (Labels : Type₀) (degree : Labels → ℕ) (X : Pointed₀) where
  module E = Gr.Expressions Labels degree
  H = R.CohomologySquares X
  module Read (g : E.Generators H) where
    eval : {d : ℕ} → E.Term d → coHomRed d ℤ/2 X
    eval = E.evaluate H g
    Covered : {d : ℕ} → coHomRed d ℤ/2 X → Type₀
    Covered {d} x = PT.∥ Σ[ t ∈ E.Term d ] eval t ≡ x ∥₁
    add : {d : ℕ} {x y : coHomRed d ℤ/2 X} → Covered x → Covered y
      → Covered (AbGroupStr._+_ (coHomRedGr d ℤ/2 X .snd) x y)
    add = PT.map2 (λ { (u , p) (v , q) → E.sum u v , cong₂ (AbGroupStr._+_ (coHomRedGr _ ℤ/2 X .snd)) p q })
    transport-eval : {d e : ℕ} (p : d ≡ e) (s : E.Term d) → eval (subst E.Term p s) ≡ subst (λ t → coHomRed t ℤ/2 X) p (eval s)
    transport-eval {d} p s = J (λ e p → eval (subst E.Term p s) ≡ subst (λ t → coHomRed t ℤ/2 X) p (eval s))
      (cong eval (substRefl {B = E.Term} s) ∙ sym (substRefl _)) p
    word : {n : ℕ} (w : W.Word) → E.Term n → E.Term (Red.output n w)
    word [] s = s
    word (a ∷ w) s = E.square a (word w s)
    module Pull {A : Pointed₀} (f : X →∙ A) where
      read : (d : ℕ) → coHomRed d ℤ/2 A → coHomRed d ℤ/2 X
      read d = coHomFun∙ d f
      word-read : {n : ℕ} (w : W.Word) (s : E.Term n) (u : coHomRed n ℤ/2 A)
        → eval s ≡ read n u → eval (word w s) ≡ read (Red.output n w) (Red.At.reduced-word A n w u)
      word-read [] s u p = p
      word-read {n} (a ∷ w) s u p = cong (Sq.SqRed⁺ (Red.output n w) a) (word-read w s u p)
        ∙ sym (Sq.SqRed⁺-natural (Red.output n w) a f (Red.At.reduced-word A n w u))
      transport-read : {d e : ℕ} (p : d ≡ e) (u : coHomRed d ℤ/2 A)
        → subst (λ t → coHomRed t ℤ/2 X) p (read d u) ≡ read e (subst (λ t → coHomRed t ℤ/2 A) p u)
      transport-read {d} p u = J (λ e p → subst (λ t → coHomRed t ℤ/2 X) p (read d u) ≡ read e (subst (λ t → coHomRed t ℤ/2 A) p u))
        (substRefl _ ∙ sym (cong (read d) (substRefl _))) p
