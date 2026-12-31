{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreLoopPower where

-- For a Moore pair M = Sⁿ ∪ₖ eⁿ⁺¹, the kth power of a map M → ΩS³
-- factors through the top cell. Another kth power kills that factor,
-- by the next composite of the cofiber sequence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; suspFun)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as S
import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.SphereAction using (scale; module Read)
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.CircleExponents using (Exponent)
open import LowMoore using (module Space)
open import MooreUnitLayers using (DegreeOf)
import MooreOrientation
open S using (∣_∣₂)

Null : {X : Type₀} → (X → L) → Type₀
Null {X} f = T.∥ ((x : X) → f x ≡ refl) ∥₁

Kills : (L → L) → Type₀ → Type₀
Kills w X = (f : X → L) → Null (w ∘ f)

abstract
  constant : (v : L) → T.∥ v ≡ refl ∥₁
  constant v = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1
    (isConnectedSubtr 2 1 (isConnectedPath 3 (sphereConnected 3) _ _)) v refl))

  zero : (k : ℕ) (g : S₊ (suc k) → L) → Null g → Sphere.value k g ≡ 1π' (2 + k)
  zero k g = T.rec (S.squash₂ _ _) (λ t → sym (GroupStr.·IdR (snd (π'Gr (suc k) (S₊∙ 3))) _)
    ∙ Sphere.from-null k g 1 (λ y → sym (rUnit (g y)) ∙ t y))

  action : (k d : ℕ) (g : S₊ (suc k) → L) (u : S₊∙ (suc k) →∙ S₊∙ (suc k)) →
    ∣ u ∣₂ ≡ pos d ℤ[ π'Gr k (S₊∙ (suc k)) ]· ∣ idfun∙ _ ∣₂ →
    T.∥ power d ∘ g ≡ g ∘ fst u ∥₁
  action k d g u a = T.rec2 T.squash₁ (λ p q → compare
      ((power d ∘ g) , p) ((g ∘ fst u) , q) same)
      (constant (power d (g (ptSn (suc k))))) (constant (g (fst u (ptSn (suc k)))))
    where
    module A = Read.Along k (S₊∙ (suc k)) g
    compare : (f h : S₊∙ (suc k) →∙ Cubical.Homotopy.Loopspace.Ω (S₊∙ 3)) →
      Sphere.value k (fst f) ≡ Sphere.value k (fst h) → T.∥ fst f ≡ fst h ∥₁
    compare f h t = T.map (λ e → let r = botᵣIso {A = S₊∙ 2} (suc k) in
        cong fst (sym (Iso.ret r f) ∙ cong (Iso.inv r) e ∙ Iso.ret r h))
      (Iso.fun S.PathIdTrunc₀Iso (sym (Read.pointed k f) ∙ t ∙ Read.pointed k h))

    same : Sphere.value k (power d ∘ g) ≡ Sphere.value k (g ∘ fst u)
    same = scale k d g ∙ cong (pos d ℤ[ π'Gr (suc k) (S₊∙ 3) ]·_) (A.natural (idfun∙ _))
      ∙ sym (homPresℤ· A.read ∣ idfun∙ _ ∣₂ (pos d)) ∙ cong (fst A.read) (sym a) ∙ sym (A.natural u)

module On (n d : ℕ) where
  module A = Space n d
  Z = typ A.M
  u = fst A.degree

  private
    module At (h : Z → L) (q : (x : S₊ (suc n)) → h (P.inr x) ≡ refl) where
      top : S₊ (2 + n) → L
      top north = h (P.inl tt)
      top south = refl
      top (merid z i) = (cong h (P.push z) ∙ q (u z)) i
      agree : (x : Z) → h x ≡ top (collapse x)
      agree (P.inl tt) = refl
      agree (P.inr x) = q x
      agree (P.push z i) j = compPath-filler (cong h (P.push z)) (q (u z)) j i

    abstract
      first : (h : Z → L) → (q : (x : S₊ (suc n)) → power d (h (P.inr x)) ≡ refl) →
        T.∥ Σ[ v ∈ (S₊ (2 + n) → L) ] power d ∘ h ≡ v ∘ collapse ∥₁
      first h q = T.∣ At.top (power d ∘ h) q , funExt (At.agree (power d ∘ h) q) ∣₁

      last : (x : Z) → suspFun u (collapse x) ≡ north
      last (P.inl tt) = refl
      last (P.inr x) = sym (merid x)
      last (P.push z i) j = merid (u z) (i ∧ ~ j)

  abstract
    factor : (h : Z → L) → T.∥ Σ[ v ∈ (S₊ (2 + n) → L) ] power d ∘ h ≡ v ∘ collapse ∥₁
    factor h = T.rec2 T.squash₁ (λ s t → first h (λ y →
      funExt⁻ s y ∙ cong h (sym (P.push y)) ∙ t))
      (action n d (h ∘ P.inr) A.degree A.mark) (constant (h (P.inl tt)))

    square : Kills (power d ∘ power d) Z
    square h = T.rec T.squash₁ (λ { (v , t) → T.rec2 T.squash₁ (λ a b →
      T.∣ (λ y → cong (power d) (funExt⁻ t y) ∙ funExt⁻ a (collapse y)
        ∙ cong v (last y) ∙ b) ∣₁)
      (action (suc n) d v (suspFun u , refl) A.suspended) (constant (v north)) }) (factor h)

    by-top : (k : ℕ) → Exponent k (π'Gr (2 + n) (S₊∙ 3)) → Kills (power k ∘ power d) Z
    by-top k e h = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ a y → cong (power k) (funExt⁻ t y) ∙ a (collapse y))
      (Sphere.to-null (suc n) v k (e _)) }) (factor h)

  abstract
    move : (f : S₊ (suc n) → S₊ (suc n)) → DegreeOf n f (suc d) →
      (w : L → L) → Kills w (typ (Space.M n (suc d))) → Kills w (P.cofib f)
    move f e w h g = T.rec T.squash₁ (λ { (q , t) → T.rec T.squash₁
      (λ a → subst (Kills w) (sym (ua a)) h g)
      (MooreOrientation.At.orient n d (f , q) t) }) e

module Layer {X Y : Type₀} (f : X → Y) where
  module Extension (h : Y → L) (q : (x : X) → h (f x) ≡ refl) where
    factor : P.cofib f → L
    factor (P.inl tt) = refl
    factor (P.inr x) = h x
    factor (P.push z i) = q z (~ i)

  abstract
    combine : (v w : L → L) → Kills w X → Kills v (P.cofib f) → Kills (v ∘ w) Y
    combine v w a b g = T.rec T.squash₁ (λ q → T.map
      (λ h y → h (P.inr y)) (b (Extension.factor (w ∘ g) q))) (a (g ∘ f))
