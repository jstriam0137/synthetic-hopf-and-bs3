{-# OPTIONS --safe --cubical --guardedness #-}
module NineJamesDetection where

-- Double on πₙ₊₃(X) is onto whenever X passes the mod-two comparison
-- through degree n+3. This is the variable-degree form of LoopDetection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
  using (πGr; π'Gr; π'-comm; π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupIso; GroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; invGroupIso; compGroupIso)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import FibreCohomology using (loop-space; between)
import LoopSquare

open import LoopDetection using (Mod; Comm; Killed; detect)
open import FirstDetection using (module On)

private
  open IsGroupHom
  forward : {G H : Group₀} (f : GroupIso G H) → Killed 4 G → Killed 4 H
  forward {H = H} f k y = sym (cong (pos 4 ℤ[ H ]·_) (Iso.sec (fst f) y))
    ∙ sym (homPresℤ· (GroupIso→GroupHom f) _ (pos 4))
    ∙ cong (Iso.fun (fst f)) (k _) ∙ pres1 (snd f)

  quotient : {G H : Group₀} (f : GroupHom G H) → isSurjective f → Comm G → Comm H
  quotient {H = H} f s c x y = T.rec2 (GroupStr.is-set (snd H) _ _)
    (λ { (a , p) (b , q) → cong₂ op (sym p) (sym q)
      ∙ sym (pres· (snd f) a b) ∙ cong (fst f) (c a b)
      ∙ pres· (snd f) b a ∙ cong₂ op q p }) (s x) (s y)
    where op = GroupStr._·_ (snd H)

  first-trivial : (X : Pointed₀) → isConnected 3 (typ X) → isContr (fst (πGr 0 X))
  first-trivial X c = isOfHLevelRetractFromIso 0 setTruncTrunc2Iso
    (isConnectedPath 2 c (pt X) (pt X))

module For (X : Pointed₀) (c : isConnected 4 (typ X)) where
  module L = LoopSquare.On X
  private
    sc : isConnected 3 (typ (Ω X))
    sc = isConnectedPath 3 c _ _

    conn : isConnected 2 (typ L.W)
    conn = isConnectedFunCancel' (fst L.square) (λ _ → tt) 2
      (isConnected→isConnectedFun 3 sc)
      (isConnected→isConnectedFun 2 (isConnectedSubtr 2 1 sc)) refl

    one : isContr (fst (π'Gr 0 (Ω X)))
    one = isOfHLevelRetractFromIso 0 (fst (π'Gr≅πGr 0 (Ω X))) (first-trivial (Ω X) sc)

    ab : Comm (πGr 0 L.W)
    ab = quotient (GroupIso→GroupHom e) (λ x → T.∣ Iso.inv (fst e) x , Iso.sec (fst e) x ∣₁)
      (quotient (L.Q.B→fib 0) (λ x → L.Q.Ker-fib→A⊂Im-B→fib 0 x (isContr→isProp one _ _))
        (π'-comm 0 {A = Ω X}))
      where e = π'Gr≅πGr 0 L.W

  abstract
    vanishing : (n : ℕ) → Mod 2 X (suc (suc (suc n))) → isContr (fst (π'Gr n L.W))
    vanishing n a = isOfHLevelRetractFromIso 0 (fst (π'Gr≅πGr n L.W))
      (detect {2} On.detect-two n L.W conn ab (λ m → forward (π'Gr≅πGr m L.W) (L.exponent m))
        (λ A k → let h = loop-space X (isConnectedSubtr 3 1 c) A (suc (suc n)) (a A k)
          in between (fst L.square) sc A (suc n) h h refl))

  private
    shift : (n : ℕ) → GroupIso (π'Gr n L.L) (π'Gr (suc n) X)
    shift n = compGroupIso (π'Gr≅πGr n L.L) (compGroupIso
      (GrIso-πΩ-π {A = X} n) (invGroupIso (π'Gr≅πGr (suc n) X)))

  abstract
    halves : (n : ℕ) → Mod 2 X (suc (suc (suc n))) →
      (x : fst (π'Gr (suc (suc n)) X)) →
      T.∥ Σ[ v ∈ fst (π'Gr (suc (suc n)) X) ] pos 2 ℤ[ π'Gr (suc (suc n)) X ]· v ≡ x ∥₁
    halves n ac x = T.map (λ { (v , e) → fst h v ,
      sym (homPresℤ· h v (pos 2)) ∙ cong (fst h) (sym (L.doubles (suc n) v) ∙ e)
        ∙ Iso.sec (fst t) x })
      (L.Q.Ker-B→fib⊂Im-A→B n (Iso.inv (fst t) x) (isContr→isProp (vanishing n ac) _ _))
      where
      t : GroupIso (π'Gr (suc n) L.L) (π'Gr (suc (suc n)) X)
      t = shift (suc n)
      h : GroupHom (π'Gr (suc n) L.L) (π'Gr (suc (suc n)) X)
      h = GroupIso→GroupHom t
