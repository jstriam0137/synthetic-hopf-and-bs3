{-# OPTIONS --safe --cubical --guardedness #-}
module MultipleDetection where

-- If X is 2-connected and acyclic through d with arbitrary
-- coefficients of exponent m, multiplication by m on π_d is
-- surjective and is invertible in all smaller positive degrees.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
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
import LoopMultiple
open import LoopDetection using (Mod; Killed; Comm)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (_[_]ₜ; multₗHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isPropIsInKer)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import StemThree.TwoPrimaryReadout using (multiply)
import FirstDetection

module By (m : ℕ) where
  private
    first : (X : Pointed₀) → isConnected 2 (typ X) → Comm (πGr 0 X) →
      Killed (m · m) (πGr 0 X) → Mod m X 1 → isConnected 3 (typ X)
    first X c comm square ac = D.detect comm (ac A killed)
      where
      module D = FirstDetection.On X c
      G = D.G
      A = Group→AbGroup G comm
      C = A [ m ]ₜ
      d = multₗHom A (pos m)
      lift-m : GroupHom G (AbGroup→Group C)
      fst lift-m x = fst d x , sym (multiply G x m m) ∙ square x
      snd lift-m = makeIsGroupHom λ x y → Σ≡Prop (isPropIsInKer d) (IsGroupHom.pres· (snd d) x y)
      torsion : Killed m (AbGroup→Group C)
      torsion z = Σ≡Prop (isPropIsInKer d) (homPresℤ· project z (pos m) ∙ snd z)
        where
        project : GroupHom (AbGroup→Group C) G
        project = fst , makeIsGroupHom λ _ _ → refl
      killed : Killed m G
      killed x = cong fst (D.annihilate C (ac C torsion) lift-m x)

  private
    open IsGroupHom
    forward : {G H : Group₀} (f : GroupIso G H) → Killed (m · m) G → Killed (m · m) H
    forward {H = H} f k y = sym (cong (pos (m · m) ℤ[ H ]·_) (Iso.sec (fst f) y))
      ∙ sym (homPresℤ· (GroupIso→GroupHom f) _ (pos (m · m)))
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

    bottom : (X : Pointed₀) (n : ℕ) → Mod m X (suc n) → Mod m X 1
    bottom X zero a = a
    bottom X (suc n) a = bottom X n (λ A k → down A (suc n) (a A k))

  detect : (n : ℕ) (X : Pointed₀) → isConnected 2 (typ X)
    → Comm (πGr 0 X) → ((r : ℕ) → Killed (m · m) (πGr r X)) → Mod m X (suc n)
    → isContr (fst (πGr n X))
  detect zero X c ab k a = first-trivial X (first X c ab (k 0) a)
  detect (suc n) X c ab k a =
    isOfHLevelRetractFromIso 0 (invIso (fst (GrIso-πΩ-π {A = X} n)))
      (detect n (Ω X) (isConnectedPath 2 sc _ _) comm
        (λ r → forward (invGroupIso (GrIso-πΩ-π {A = X} r)) (k (suc r)))
        (λ A p → loop-space X sc A (suc n) (a A p)))
    where
    sc = first X c ab (k 0) (bottom X (suc n) a)
    shift = GrIso-πΩ-π {A = X} 0
    comm : Comm (πGr 0 (Ω X))
    comm = quotient (GroupIso→GroupHom (invGroupIso shift))
      (λ x → T.∣ Iso.fun (fst shift) x , Iso.ret (fst shift) x ∣₁) (π-comm 0 {A = X})

  module On (X : Pointed₀) (c : isConnected 4 (typ X)) where
    module L = LoopMultiple.On.By X m
    private
      sc : isConnected 3 (typ (Ω X))
      sc = isConnectedPath 3 c _ _

      conn : isConnected 2 (typ L.W)
      conn = isConnectedFunCancel' (fst (LoopMultiple.On.pow X m)) (λ _ → tt) 2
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
      vanishing : (n : ℕ) → Mod m X (suc (suc (suc n))) → isContr (fst (π'Gr n L.W))
      vanishing n a = isOfHLevelRetractFromIso 0 (fst (π'Gr≅πGr n L.W))
        (detect n L.W conn ab (λ n → forward (π'Gr≅πGr n L.W) (L.exponent n))
          (λ A k → let h = loop-space X (isConnectedSubtr 3 1 c) A (suc (suc n)) (a A k)
            in between (fst (LoopMultiple.On.pow X m)) sc A (suc n) h h refl))
