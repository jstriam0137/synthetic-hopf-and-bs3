{-# OPTIONS --safe --cubical --guardedness #-}
module LoopDetection where

-- For a connected space with abelian fundamental group and homotopy
-- groups killed by four, degree-one detection can be iterated. The
-- cohomological range decreases by one each time the space is looped.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
  using (πGr; π'Gr; π-comm; π'-comm; π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupIso; GroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; invGroupIso)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import FibreCohomology using (Acyclic; loop-space; between; down)
import LoopSquare

Comm : Group₀ → Type₀
Comm G = (x y : fst G) → GroupStr._·_ (snd G) x y ≡ GroupStr._·_ (snd G) y x

Killed : ℕ → Group₀ → Type₀
Killed m G = (x : fst G) → pos m ℤ[ G ]· x ≡ GroupStr.1g (snd G)

Mod : ℕ → Pointed₀ → ℕ → Type₁
Mod m X n = (A : AbGroup ℓ-zero) → Killed m (AbGroup→Group A) → Acyclic (typ X) A n

First : ℕ → Type₁
First m = (X : Pointed₀) → isConnected 2 (typ X) → Comm (πGr 0 X) →
  Killed 4 (πGr 0 X) → Mod m X 1 → isConnected 3 (typ X)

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

  bottom : {m : ℕ} (X : Pointed₀) (n : ℕ) → Mod m X (suc n) → Mod m X 1
  bottom X zero a = a
  bottom {m} X (suc n) a = bottom {m} X n (λ A k → down A (suc n) (a A k))

detect : {m : ℕ} → First m → (n : ℕ) (X : Pointed₀) → isConnected 2 (typ X)
  → Comm (πGr 0 X) → ((r : ℕ) → Killed 4 (πGr r X)) → Mod m X (suc n)
  → isContr (fst (πGr n X))
detect first zero X c ab k a = first-trivial X (first X c ab (k 0) a)
detect {m} first (suc n) X c ab k a =
  isOfHLevelRetractFromIso 0 (invIso (fst (GrIso-πΩ-π {A = X} n)))
    (detect {m} first n (Ω X) (isConnectedPath 2 sc _ _) comm
      (λ r → forward (invGroupIso (GrIso-πΩ-π {A = X} r)) (k (suc r)))
      (λ A p → loop-space X sc A (suc n) (a A p)))
  where
  sc = first X c ab (k 0) (bottom {m} X (suc n) a)
  shift = GrIso-πΩ-π {A = X} 0
  comm : Comm (πGr 0 (Ω X))
  comm = quotient (GroupIso→GroupHom (invGroupIso shift))
    (λ x → T.∣ Iso.fun (fst shift) x , Iso.ret (fst shift) x ∣₁) (π-comm 0 {A = X})

module On (X : Pointed₀) (c : isConnected 4 (typ X)) where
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
    vanishing : {m : ℕ} → First m → Mod m X 9 → isContr (fst (π'Gr 6 L.W))
    vanishing {m} first a = isOfHLevelRetractFromIso 0 (fst (π'Gr≅πGr 6 L.W))
      (detect {m} first 6 L.W conn ab (λ n → forward (π'Gr≅πGr n L.W) (L.exponent n))
        (λ A k → let h = loop-space X (isConnectedSubtr 3 1 c) A 8 (a A k)
          in between (fst L.square) sc A 7 h h refl))
