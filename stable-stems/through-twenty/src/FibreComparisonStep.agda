{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FibreComparisonStep where

-- A mod-p acyclic fibre through degree d identifies the multiplication
-- squares in degree d. If no p-torsion is lost there, the comparison
-- is also onto modulo p in degree d+1.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import MultipleLift using (Divides; module By)
open import ThreeByThree using (Reflects)
open import RelativeMultiple using (Divisible)
open import LoopDetection using (Mod)
import MultipleDetection
open IsGroupHom

module At (p n : ℕ) {A B : Pointed₀} (j : A →∙ B)
  (c : isConnected 4 (typ (π'LES.fib j))) (test : Mod p (π'LES.fib j) (4 + n)) where
  module Q = π'LES j
  k = 3 + n
  X = π'Gr (suc k) A
  Y = π'Gr (suc k) B
  i = Q.A→B (suc k)
  f = Q.A→B k
  private
    module V = MultipleDetection.By.On p Q.fib c
    module M = By.Exact p (Q.fib→A k) f (Q.B→fib (2 + n))
      (Q.Ker-A→B⊂Im-fib→A k) (Q.Im-fib→A⊂Ker-A→B k)
      (Q.Ker-B→fib⊂Im-A→B (2 + n)) (Q.Im-A→B⊂Ker-B→fib (2 + n))
      (π'-comm (2 + n) {A = A})
    Z = π'Gr k Q.fib
    module L = GroupStr (snd Y)
    module R = GroupStr (snd Z)
    d = Q.B→fib k
    r = Q.fib→A k

    abstract
      enough : isContr (fst (π'Gr (suc n) V.L.W))
      enough = V.vanishing (suc n) test

      divide : Divisible p Z
      divide = V.L.At.divide (suc n) enough

  Modulo : fst Y → Type₀
  Modulo y = T.∥ Σ[ x ∈ fst X ] Σ[ v ∈ fst Y ] fst i x L.· (pos p ℤ[ Y ]· v) ≡ y ∥₁

  abstract
    square : Divides p f
    square = M.square divide (V.L.At.cancel n enough)

    next : Reflects p f → (y : fst Y) → Modulo y
    next test y = T.rec T.squash₁ (λ { (z , a) → T.rec T.squash₁
      (λ { (v , t) → adjust v (homPresℤ· d v (pos p) ∙ cong (pos p ℤ[ Z ]·_) t ∙ a) })
      (Q.Ker-fib→A⊂Im-B→fib k z (test _ (sym (homPresℤ· r z (pos p))
        ∙ cong (fst r) a ∙ Q.Im-B→fib⊂Ker-fib→A k _ T.∣ y , refl ∣₁)
        (Q.Im-fib→A⊂Ker-A→B k _ T.∣ z , refl ∣₁))) }) (divide (fst d y))
      where
      adjust : (v : fst Y) → fst d (pos p ℤ[ Y ]· v) ≡ fst d y → Modulo y
      adjust v q = T.map (λ { (w , e) → w , v , cong (L._· (pos p ℤ[ Y ]· v)) e
        ∙ sym (L.·Assoc _ _ _) ∙ cong (y L.·_) (L.·InvL _) ∙ L.·IdR _ })
        (Q.Ker-B→fib⊂Im-A→B k (y L.· L.inv (pos p ℤ[ Y ]· v)) (pres· (snd d) _ _
          ∙ cong (fst d y R.·_) (presinv (snd d) _ ∙ cong R.inv q) ∙ R.·InvR _))
