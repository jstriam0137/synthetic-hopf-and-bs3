{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiteheadComponent where

-- The restriction on an axis has only one component of fillings.
-- Choose a component of the nullhomotopies on the full sphere,
-- keeping the information that mere nullity would discard.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import WhiteheadDifference
import WhiteheadNull

Z = Tr.hLevelTrunc∙ 24 (S₊∙ 20)
D = Tr.hLevelTrunc∙ 25 (S₊∙ 21)
module W = WhiteheadDifference.At 9
private
  truncate : S₊∙ 21 →∙ D
  truncate = Tr.∣_∣ₕ , refl
  suspend : S₊∙ 20 →∙ Ω D
  suspend = Ω→ truncate ∘∙ toSuspPointed (S₊∙ 20)
  level : isOfHLevel 24 (typ (Ω D))
  level = isOfHLevelPath' 24 (Tr.isOfHLevelTrunc 25) _ _

  opaque
    trunc-high : isConnectedFun 25 (fst truncate)
    trunc-high = elim.isConnectedPrecompose (fst truncate) 25
      (λ P → Tr.elim (λ x → P x .snd) , λ _ → refl)

    high : isConnectedFun 24 (fst suspend)
    high = isConnectedComp _ _ 24 (isConnectedΩ^→ 24 1 truncate trunc-high)
      (isConnectedFunSubtr 24 16 _ (isConnectedσ 19 {A = S₊∙ 20} (sphereConnected 20)))

    connected : isConnected 13 (typ (Ω D))
    connected = isConnectedFun→isConnected 13 (isConnectedFunCancel (fst suspend) (λ _ → tt) 12
      (isConnectedFunSubtr 12 12 _ high) (isConnected→isConnectedFun 13
        (isConnectedSubtr 13 8 (sphereConnected 20))))

  up : Z →∙ Ω D
  up = Tr.rec level (fst suspend) , snd suspend
  e = elim.isIsoPrecompose (fst suspend) 24 (λ _ → typ Z , Tr.isOfHLevelTrunc 24) high
  down = Iso.inv e Tr.∣_∣ₕ
  opaque
    retract : (x : typ Z) → down (fst up x) ≡ x
    retract = Tr.elim (λ x → isOfHLevelPath 24 (Tr.isOfHLevelTrunc 24) _ _)
      (funExt⁻ (Iso.sec e Tr.∣_∣ₕ))

module On (q : Ω (S₊∙ 11) →∙ Z) where
  Null = (s : S₊ 20) → fst q (fst W.w s) ≡ pt Z
  private
    module A = WhiteheadNull.At.In 9 tt D (isOfHLevelPlus 6 level) (up ∘∙ q)
    opaque
      exists : T.∥ A.Boundary ∥₁
      exists = Dim.sphere 10 _ (λ x → isConnectedPath 11 (isConnectedSubtr 12 1 connected) _ _)
      alike : (p q : A.Boundary) → T.∥ p ≡ q ∥₁
      alike p q = T.map funExt (Dim.sphere 10 (λ x → p x ≡ q x)
        (λ x → isConnectedPath 11 (isConnectedPath 12 connected _ _) _ _))
      assemble : A.Boundary → Null
      assemble h s = sym (retract _) ∙ cong down (A.Along.null h s ∙ sym (snd up)) ∙ retract _

  opaque
    component : ST.∥ Null ∥₂
    component = T.rec→Set ST.squash₂ (λ h → ST.∣ assemble h ∣₂)
      (λ p q → T.rec (ST.squash₂ _ _) (cong (λ h → ST.∣ assemble h ∣₂)) (alike p q)) exists
