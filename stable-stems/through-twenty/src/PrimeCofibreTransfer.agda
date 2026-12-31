{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimeCofibreTransfer where

-- A mod-p cohomology comparison transfers reduced p-torsion forwards.
-- For the reverse comparison a finite exponent in the next degree
-- suffices. No finite generation of any group is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
import Cubical.Data.Nat.Properties
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import FibreCohomology using (fibre; pull)
open import LoopDetection using (Killed)
open import MultipleLift using (Divides; module By)
open import PrimeTransfer using (Reduced)
open import StemSeven.TorsionTransfer using (Inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
import MultipleDetection
open IsGroupHom

Comparison : (p : ℕ) {A B : Type₀} → (A → B) → Type₁
Comparison p f = (D : AbGroup ℓ-zero) → Killed p (AbGroup→Group D) →
  (k : ℕ) → isEquiv (pull f (EM D k))

module On (p n : ℕ) {A B : Pointed₀} (f : A →∙ B) (c : isConnected 3 (typ B))
  (conn : isConnected 4 (typ (π'LES.fib f))) (test : Comparison p (fst f)) where
  module Q = π'LES f
  X = π'Gr (3 + n) A
  Y = π'Gr (3 + n) B
  h = Q.A→B (3 + n)
  private
    module V = MultipleDetection.By.On p Q.fib conn
    module I = V.L.At n
    module J = V.L.At (suc n)
    module D = By.Exact p (Q.fib→A (3 + n)) h (Q.B→fib (2 + n))
      (Q.Ker-A→B⊂Im-fib→A (3 + n)) (Q.Im-fib→A⊂Ker-A→B (3 + n))
      (Q.Ker-B→fib⊂Im-A→B (2 + n)) (Q.Im-A→B⊂Ker-B→fib (2 + n))
      (π'-comm (2 + n) {A = A})

    abstract
      vanishing : (r : ℕ) → isContr (fst (π'Gr r V.L.W))
      vanishing r = V.vanishing r (λ D k → fibre (fst f) c D (3 + r)
        (isEquiv→isEmbedding (test D k (4 + r))) (pt B))

  abstract
    divide : Divides p h
    divide = D.square (J.divide (vanishing (suc n))) (I.cancel (vanishing (suc n)))

  module Back (m : ℕ) (i : Inverse p m) (bound : Killed (p · m) (π'Gr (4 + n) B)) where
    private
      F = π'Gr (3 + n) Q.fib
      j = Q.fib→A (3 + n)
      d = Q.B→fib (3 + n)
      cancel : (v : fst F) → pos p ℤ[ F ]· v ≡ 1π' (4 + n) → v ≡ 1π' (4 + n)
      cancel = J.cancel (vanishing (2 + n))

      abstract
        small : (v : fst F) → isInKer j v → pos m ℤ[ F ]· v ≡ 1π' (4 + n)
        small v r = cancel _ (sym (multiply F v p m) ∙
          T.rec (S.squash₂ _ _) (λ { (z , e) →
            cong (pos (p · m) ℤ[ F ]·_) (sym e) ∙ sym (homPresℤ· d z (pos (p · m)))
            ∙ cong (fst d) (bound z) ∙ pres1 (snd d) }) (Q.Ker-fib→A⊂Im-B→fib (3 + n) v r))

        detect : (v : fst F) → pos p ℤ[ X ]· fst j v ≡ 1π' (4 + n) → fst j v ≡ 1π' (4 + n)
        detect v r = sym (snd i X (fst j v) r) ∙ cong (pos (fst i) ℤ[ X ]·_)
          (sym (homPresℤ· j v (pos m)) ∙ cong (fst j)
            (cancel _ (sym (multiply F v p m) ∙ cong (λ k → pos k ℤ[ F ]· v)
              (Cubical.Data.Nat.Properties.·-comm p m) ∙ multiply F v m p
              ∙ small _ (homPresℤ· j v (pos p) ∙ r))) ∙ pres1 (snd j))
          ∙ rUnitℤ· X (pos (fst i))

    abstract
      reflect : (x : fst X) → pos p ℤ[ X ]· x ≡ 1π' (4 + n) → isInKer h x → x ≡ 1π' (4 + n)
      reflect x r u = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
        ∙ detect v (cong (pos p ℤ[ X ]·_) t ∙ r) }) (Q.Ker-A→B⊂Im-fib→A (3 + n) x u)

      reverse : Reduced p Y → Reduced p X
      reverse e x r = reflect _ r (homPresℤ· h x (pos p) ∙ e (fst h x)
        (cong (pos p ℤ[ Y ]·_) (sym (homPresℤ· h x (pos p)))
          ∙ sym (homPresℤ· h _ (pos p)) ∙ cong (fst h) r ∙ pres1 (snd h)))
