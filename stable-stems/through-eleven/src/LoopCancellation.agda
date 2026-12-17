{-# OPTIONS --safe --cubical --guardedness #-}
module LoopCancellation where

-- The companion to NineJamesDetection.For.halves. A mod-two
-- comparison one degree further gives uniqueness of a half.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'Gr≅πGr; GrIso-πΩ-π; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; invGroupIso; compGroupIso)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import LoopDetection using (Mod)
import NineJamesDetection as Detection

module For (X : Pointed₀) (c : isConnected 4 (typ X))
  (n : ℕ) (acyclic : Mod 2 X (suc (suc (suc n)))) where
  module D = Detection.For X c
  module L = D.L
  module Q = L.Q
  private
    open IsGroupHom
    B = π'Gr n L.L
    G = π'Gr (suc n) X
    shift : GroupIso B G
    shift = compGroupIso (π'Gr≅πGr n L.L) (compGroupIso
      (GrIso-πΩ-π {A = X} n) (invGroupIso (π'Gr≅πGr (suc n) X)))
    down = GroupIso→GroupHom (invGroupIso shift)

    abstract
      loop : (x : fst B) → pos 2 ℤ[ B ]· x ≡ 1π' (suc n) → x ≡ 1π' (suc n)
      loop x p = T.rec (S.squash₂ _ _) (λ { (v , e) → sym e
        ∙ cong (fst (Q.fib→A n)) (isContr→isProp (D.vanishing n acyclic) v (1π' (suc n)))
        ∙ pres1 (snd (Q.fib→A n)) })
        (Q.Ker-A→B⊂Im-fib→A n x (L.doubles n x ∙ p))

  abstract
    cancel : (x : fst G) → pos 2 ℤ[ G ]· x ≡ 1π' (suc (suc n)) → x ≡ 1π' (suc (suc n))
    cancel x p = sym (Iso.sec (fst shift) x) ∙ cong (Iso.fun (fst shift))
      (loop (fst down x) (sym (homPresℤ· down x (pos 2)) ∙ cong (fst down) p ∙ pres1 (snd down)))
      ∙ pres1 (snd shift)
