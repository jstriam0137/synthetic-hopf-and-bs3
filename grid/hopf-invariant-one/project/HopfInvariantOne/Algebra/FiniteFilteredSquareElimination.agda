{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.FiniteFilteredSquareElimination where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HopfInvariantOne.Algebra.FiniteFilteredCochainElimination as Stair

-- A finite filtration needs square-zero only in its retained window.
-- Strip a column by removing the differential of its local primitive;
-- the remaining cycle then lies in the actual shorter complex.
module At (G : ℕ → AbGroup ℓ-zero)
  (d : ∀ j → AbGroupHom (G j) (G j))
  (b : ∀ j → AbGroupHom (G j) (G (suc j)))
  (twice : ∀ j x → AbGroupStr._+_ (G j .snd) x x ≡ AbGroupStr.0g (G j .snd)) where
  open Stair.At G d b
  T : ∀ j n → Row j n → Row j n
  T j n = total j n (Gp.0g j)
  add : ∀ j n → Row j n → Row j n → Row j n
  add j zero tt tt = tt
  add j (suc n) (x , xs) (y , ys) = Gp._+_ j x y , add (suc j) n xs ys
  incl : ∀ j n → Row (suc j) n → Row j (suc n)
  incl j n xs = Gp.0g j , xs
  SquareZero : ∀ j n → Type₀
  SquareZero j n = ∀ z → T j n (T j n z) ≡ zeros j n

  private
    shuffle : ∀ j w x y z → Gp._+_ j (Gp._+_ j w x) (Gp._+_ j y z) ≡ Gp._+_ j (Gp._+_ j w y) (Gp._+_ j x z)
    shuffle j w x y z = sym (Gp.+Assoc j _ _ _) ∙ cong (Gp._+_ j w)
      (Gp.+Assoc j _ _ _ ∙ cong (λ a → Gp._+_ j a z) (Gp.+Comm j x y) ∙ sym (Gp.+Assoc j _ _ _)) ∙ Gp.+Assoc j _ _ _
    total-add : ∀ j n u v x y → total j n (Gp._+_ j u v) (add j n x y) ≡ add j n (total j n u x) (total j n v y)
    total-add j zero u v tt tt = refl
    total-add j (suc n) u v (x , xs) (y , ys) = ΣPathP
      (cong (Gp._+_ j (Gp._+_ j u v)) (IsGroupHom.pres· (d j .snd) x y) ∙ shuffle j _ _ _ _
      , cong (λ t → total (suc j) n t (add (suc j) n xs ys)) (IsGroupHom.pres· (b j .snd) x y)
        ∙ total-add (suc j) n (B j x) (B j y) xs ys)
    T-add : ∀ j n x y → T j n (add j n x y) ≡ add j n (T j n x) (T j n y)
    T-add j n x y = cong (λ u → total j n u (add j n x y)) (sym (Gp.+IdL j _))
      ∙ total-add j n (Gp.0g j) (Gp.0g j) x y
    T-incl : ∀ j n xs → T j (suc n) (incl j n xs) ≡ incl j n (T (suc j) n xs)
    T-incl j n xs = ΣPathP (Gp.+IdL j _ ∙ IsGroupHom.pres1 (d j .snd)
      , cong (λ u → total (suc j) n u xs) (IsGroupHom.pres1 (b j .snd)))
    tail-square : ∀ j n → SquareZero j (suc n) → SquareZero (suc j) n
    tail-square j n sq xs = sym (cong snd (T-incl j n (T (suc j) n xs)))
      ∙ sym (cong (λ t → T j (suc n) t .snd) (T-incl j n xs)) ∙ cong snd (sq (incl j n xs))
    plus-zero : ∀ j n → add j n (zeros j n) (zeros j n) ≡ zeros j n
    plus-zero j zero = refl
    plus-zero j (suc n) = ΣPathP (Gp.+IdL j _ , plus-zero (suc j) n)
    undo : ∀ j n w z → add j n w (add j n z w) ≡ z
    undo j zero tt tt = refl
    undo j (suc n) (w , ws) (z , zs) = ΣPathP
      (cong (Gp._+_ j w) (Gp.+Comm j z w) ∙ Gp.+Assoc j w w z
       ∙ cong (λ a → Gp._+_ j a z) (twice j w) ∙ Gp.+IdL j z , undo (suc j) n ws zs)

  solve : ∀ j n → Active j n → SquareZero j n → (z : Row j n) → T j n z ≡ zeros j n
    → Σ[ y ∈ Row j n ] T j n y ≡ z
  solve j zero active sq tt closed = tt , refl
  solve j (suc n) (fill-head , active) sq z@(x , xs) closed = y , computes
    where
    head-sol = fill-head x (sym (Gp.+IdL j (D j x)) ∙ cong fst closed)
    t : Row j (suc n)
    t = head-sol .fst , zeros (suc j) n
    residual = add j (suc n) z (T j (suc n) t)
    residual-closed : T j (suc n) residual ≡ zeros j (suc n)
    residual-closed = T-add j (suc n) z (T j (suc n) t) ∙ cong₂ (add j (suc n)) closed (sq t) ∙ plus-zero j (suc n)
    drop : residual ≡ incl j n (residual .snd)
    drop = ΣPathP (cong (Gp._+_ j x) (Gp.+IdL j _ ∙ head-sol .snd) ∙ twice j x , refl)
    rest-closed : T (suc j) n (residual .snd) ≡ zeros (suc j) n
    rest-closed = sym (cong snd (T-incl j n (residual .snd)))
      ∙ sym (cong (λ u → T j (suc n) u .snd) drop) ∙ cong snd residual-closed
    tail = solve (suc j) n active (tail-square j n sq) (residual .snd) rest-closed
    y = add j (suc n) t (incl j n (tail .fst))
    computes : T j (suc n) y ≡ z
    computes = T-add j (suc n) t (incl j n (tail .fst))
      ∙ cong (add j (suc n) (T j (suc n) t)) (T-incl j n (tail .fst) ∙ cong (incl j n) (tail .snd) ∙ sym drop)
      ∙ undo j (suc n) (T j (suc n) t) z
