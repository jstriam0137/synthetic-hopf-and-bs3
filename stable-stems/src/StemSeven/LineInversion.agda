{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LineInversion where

-- Negation on K(ℤ,2) comes from a degree −1 map on the two-sphere.
-- A based map to any loop space sends this reflection to inversion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isOfHLevel)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (sym≡cong-sym)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.S1 using (base)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (-ₖ_)
open import Cubical.ZCohomology.Properties using (isConnectedKn)

K = coHomK-ptd 2
X = typ K
o = pt K
S = S₊∙ 2
Z = typ S
ι : Z → X
ι t = Tr.∣ t ∣ₕ
ν : Z → Z
ν north = north
ν south = north
ν (merid x i) = (merid base ∙ sym (merid x)) i

D = P.cofib∙ ι

private
  module At {A : Type₀} {a : A} where
    L = a ≡ a
    Chart : (u v : L) → u ≡ v → Type₀
    Chart u v p = Σ[ r ∈ (u ≡ sym u) ] Σ[ s ∈ (u ≡ sym v) ]
      ((q : u ≡ v) → PathP (λ i → r i ≡ s i) (p ∙ sym q) (cong sym q))
    chart : (u : L) → refl ≡ u → (v : L) (p : u ≡ v) → Chart u v p
    chart u₀ h = J {x = refl {x = a}} (λ u _ → (v : L) (p : u ≡ v) → Chart u v p)
      (λ v p → J (Chart refl) (refl , refl , λ q → sym (lUnit (sym q)) ∙ sym≡cong-sym q) p) h

    module Apply (f : Z → L) (h : f north ≡ refl) where
      w = chart (f north) (sym h) (f south) (cong f (merid base))
      act : (z : Z) → f (ν z) ≡ sym (f z)
      act north = fst w
      act south = fst (snd w)
      act (merid x j) i =
        (_◁_ {A = λ k → fst w k ≡ fst (snd w) k}
          (cong-∙ f (merid base) (sym (merid x))) (snd (snd w) (cong f (merid x)))) i j

abstract
  sign : {A : Type₀} {a : A} (f : Z → a ≡ a) → f north ≡ refl →
    (z : Z) → f (ν z) ≡ sym (f z)
  sign = At.Apply.act

  natural : (x : Z) → ι (ν x) ≡ -ₖ ι x
  natural north = refl
  natural south = refl
  natural (merid x i) = refl

  conn : isConnected 5 (typ D)
  conn = isConnectedCofib 3 {f = ι} (elim.isConnectedPrecompose ι 4
    (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , λ s → refl))

record Axis : Type₁ where
  field
    A : Pointed₀
    c : isConnected 3 (typ A)
    swap : typ A → typ A
    fix : swap (pt A) ≡ pt A
    line : Z → typ A
    basepoint : line north ≡ pt A
    change : (z : Z) → swap (line z) ≡ line (ν z)
    extend : (Y : Type₀) (h : isOfHLevel 4 Y) (f g : typ A → Y) →
      ((x : Z) → f (line x) ≡ g (line x)) → (x : typ A) → f x ≡ g x

sphere : Axis
sphere = record { A = S ; c = sphereConnected 2 ; swap = ν ; fix = refl ; line = λ x → x
  ; basepoint = refl ; change = λ z → refl ; extend = λ _ _ _ _ p → p }

classifying : Axis
classifying = record { A = K ; c = isConnectedKn 1 ; swap = -ₖ_ ; fix = refl ; line = ι
  ; basepoint = refl ; change = λ z → sym (natural z)
  ; extend = λ Y h f g → Tr.elim (λ x → Cubical.Foundations.HLevels.isOfHLevelPath 4 h (f x) (g x)) }
