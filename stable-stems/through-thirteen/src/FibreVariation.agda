{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreVariation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (fiber; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lCancel; lUnit; rUnit; rCancel; assoc)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos; abs; ℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙; ΩfunExtIso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; IsoΩSphereMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import CellObstruction using (Null; free; pointed; attach)
import LoopSquare
open ST using (∣_∣₂)

-- A family parametrised by a sphere is constant precisely when its
-- reduced variation is null. Keep the loop multiplication explicit.
open import Cubical.Homotopy.Loopspace using (isComm∙; EH)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Foundations.Isomorphism using (compIso)
open import Cubical.HITs.Sn.Degree using (degree)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import MooreMapping
import JamesPair

abstract
  wedge : Dim.Dimension ℓ-zero 10 (typ JamesPair.W)
  wedge = Dim.pushout 9 _ _
    (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken
      (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken Dim.unit)))))))))
    (Dim.weaken (Dim.weaken (Dim.weaken (Dim.sphere 7)))) (Dim.sphere 10)

  along : {X Y Z : Type₀} (n : ℕ) (u : X → Y) → isConnectedFun n u →
    isOfHLevel (suc n) Z → (f : Y → Z) → Null (f ∘ u) → Null f
  along n u c h f = T.map (λ { (z , p) → z , funExt
    (Iso.inv (elim.isIsoPrecompose u n
      (λ y → (f y ≡ z) , isOfHLevelPath' n h _ _) c) (funExt⁻ p)) })

module Family (n : ℕ) (B : Pointed₀) where
  S = S₊∙ n
  A = S →∙ B ∙
  L = Ω B
  K = Ω A
  ev : typ S → typ K → typ L
  ev x p = cong (λ z → fst z x) p

  module At {F : Type₀} (r : S₊ n → F → typ L) where
    u = r (pt S)
    normal : F → typ K
    normal y = Iso.inv (ΩfunExtIso S B)
      ((λ x → sym (u y) ∙ r x y) , lCancel (u y))

    abstract
      recover : (y : F) (x : typ S) → r x y ≡ u y ∙ ev x (normal y)
      recover y x = sym (compPathl-cancel (u y) (r x y))

module Low (U : Pointed₀) (c : isConnected 19 (typ U)) (h : isOfHLevel 21 (typ U)) where
  B = Ω U
  open Family 3 B
  module X = LoopSquare.On A
  module Y = LoopSquare.On B
  d = fst X.square
  s = fst Y.square
  four = s ∘ s

  private
    e = compIso (ΩfunExtIso S B) (invIso (IsoΩSphereMap {A = L} 3))
    cL : isConnected 17 (typ L)
    cL = isConnectedPath 17 (isConnectedPath 18 c _ _) _ _
    cK : isConnected 14 (typ K)
    cK = isConnectedRetractFromIso 14 e
      (isConnectedPath 14 (isConnectedPath 15 (isConnectedPath 16 cL _ _) _ _) _ _)
    hK : isOfHLevel 16 (typ K)
    hK = isOfHLevelRetractFromIso 16 e
      (isOfHLevelPath' 16 (isOfHLevelPath' 17 (isOfHLevelPath' 18
        (isOfHLevelPath' 19 (isOfHLevelPath' 20 h _ _) _ _) _ _) _ _) _ _)

    twice : (x y : typ L) → s (x ∙ y) ≡ s x ∙ s y
    twice x y = assoc (x ∙ y) x y
      ∙ cong (_∙ y) (sym (assoc x y x) ∙ cong (x ∙_) (EH {A = U} 0 y x) ∙ assoc x x y)
      ∙ sym (assoc (x ∙ x) y y)

    distribute : (x y : typ L) → four (x ∙ y) ≡ four x ∙ four y
    distribute x y = cong s (twice x y) ∙ twice (s x) (s y)

    evaluate : (x : typ S) (p : typ K) → four (ev x p) ≡ ev x (d (d p))
    evaluate x p = cong s (sym (cong-∙ (λ a → fst a x) p p))
      ∙ sym (cong-∙ (λ a → fst a x) (d p) (d p))

  module For {F : Type₀} (w : typ JamesPair.W → F)
      (g : S₊ 13 → S₊ 13) (e₂ : abs (degree 13 g) ≡ 2)
      (m : P.cofib g → P.cofib w) (cm : isConnectedFun 16 m) where
    module M = MooreMapping.At g e₂ A (isConnectedSubtr 2 12 cK)
    abstract
      vanish : (a : F → typ K) → Null (d ∘ d ∘ a)
      vanish a = T.rec T.squash₁ (λ { (f , p) → T.map
        (λ { (z , r) → z , funExt λ x → cong (d ∘ d) (sym (p x)) ∙ funExt⁻ r (P.inr x) })
        (along 15 m (isConnectedFunSubtr 15 1 m cm) hK (d ∘ d ∘ f) (M.kill (f ∘ m))) })
        (attach w a (T.map (λ l → refl , funExt l) (wedge (λ x → a (w x) ≡ refl)
          (λ _ → isConnectedSubtr 11 2 (isConnectedPath 13 cK _ _)))))

      quiet : (r : S₊ 3 → F → typ L) → Null {Y = F → typ L} (λ x y → four (r x y))
      quiet r = T.rec T.squash₁ (λ { (z , p) → Tr.rec T.squash₁ (λ t →
        T.∣ (λ y → four (At.u r y)) , funExt (λ x → funExt λ y →
          cong four (At.recover r y x) ∙ distribute _ _
          ∙ cong (four (At.u r y) ∙_) (evaluate x (At.normal r y)
            ∙ cong (ev x) (funExt⁻ p y ∙ t)) ∙ sym (rUnit _)) ∣₁)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 12 cK) z refl)) })
        (vanish (At.normal r))
