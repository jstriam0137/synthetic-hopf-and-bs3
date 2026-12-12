{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PowerTargetHit where

-- Every free map Y → ΩΣY extends over a pointed family with Y ≃ S¹¹.
-- Only this single fibre is trivialized. All other fibres use their
-- intrinsic suspension unit and the same signed power.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
open import Cubical.HITs.Susp using (Susp∙; toSusp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import CrossPower using (power)
import LineRead
open import PowerAgreement using (T; o; Hit)

Map : Type₀ → Type₀
Map Y = Y → typ (Ω (Susp∙ Y))

private
  integer : {X : Type₀} {u : X} → ℤ → (u ≡ u) → u ≡ u
  integer (pos n) = power n
  integer (negsuc n) = sym ∘ power (suc n)

  scheme : (Y : Type₀) → Y → ℤ → Map Y
  scheme Y d m = integer m ∘ toSusp (Y , d)

  Covers : Type₀ → Type₀
  Covers Y = (d : Y) (v : Map Y) → PT.∥ Σ[ m ∈ ℤ ] v ≡ scheme Y d m ∥₁

  module At where
    open LineRead.Read 10
    E = S →∙ Ω B
    G = π'Gr 10 (Ω B)
    unit : E
    unit = A.lower (idfun∙ B)
    opposite : E → E
    opposite f = (sym ∘ fst f) , cong sym (snd f)
    scale : ℤ → E
    scale (pos n) = mul n unit
    scale (negsuc n) = opposite (mul (suc n) unit)

    abstract
      inverse : (f : E) → ST.∣ opposite f ∣₂ ≡ GroupStr.inv (snd G) ST.∣ f ∣₂
      inverse f = GroupTheory.invUniqueR G {g = ST.∣ f ∣₂}
        (cong ST.∣_∣₂ (sym (A.combine f (opposite f))
          ∙ →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → rCancel (fst f x))))

      scalar : (m : ℤ) → ST.∣ scale m ∣₂ ≡ m ℤ[ G ]· ST.∣ unit ∣₂
      scalar (pos n) = multiple n unit
      scalar (negsuc n) = inverse (mul (suc n) unit)
        ∙ cong (GroupStr.inv (snd G)) (multiple (suc n) unit)
        ∙ sym (ℤ·-negsuc G n ST.∣ unit ∣₂)

      evaluate : (m : ℤ) (x : typ S) → fst (scale m) x ≡ scheme (typ S) (pt S) m x
      evaluate (pos n) x = computed n unit x
        ∙ cong (power n) (sym (doubleCompPath-filler refl (toSusp S x) refl))
      evaluate (negsuc n) x = cong sym (computed (suc n) unit x
        ∙ cong (power (suc n)) (sym (doubleCompPath-filler refl (toSusp S x) refl)))

      solve : (f : E) (m : ℤ)
        → ST.∣ Iso.fun A.adj f ∣₂ ≡ m ℤ[ π'Gr 11 B ]· ST.∣ idfun∙ B ∣₂
        → PT.∥ Σ[ k ∈ ℤ ] fst f ≡ scheme (typ S) (pt S) k ∥₁
      solve f m q = PT.map (λ p → m , cong fst p ∙ funExt (evaluate m))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = f} {b = scale m})
          (cong ST.∣_∣₂ (sym (Iso.ret A.adj f)) ∙ cong (fst (fst A.down)) q
            ∙ homPresℤ· (GroupEquiv→GroupHom A.down) ST.∣ idfun∙ B ∣₂ m ∙ sym (scalar m)))

      based : (f : E) → PT.∥ Σ[ m ∈ ℤ ] fst f ≡ scheme (typ S) (pt S) m ∥₁
      based f = let a = πₙ'Sⁿ-gen-by-idfun 11 ST.∣ Iso.fun A.adj f ∣₂ in solve f (fst a) (snd a)

      covers : Covers (typ S)
      covers d v = Tr.rec PT.squash₁ (λ p → PT.map
        (λ { (m , a) → m , a ∙ cong (λ z → scheme (typ S) z m) p })
        (Tr.rec PT.squash₁ (λ q → based (v , q))
          (fst (isConnectedPath 1 (isConnectedSubtr 2 10
            (isConnectedPathSⁿ 11 (pt B) (pt B))) (v (pt S)) refl))))
        (fst (isConnectedSubtr 1 10 (isConnectedPathSⁿ 10 (pt S) d)))

abstract
  hit-all : (D : T → Type₀) (d : (x : T) → D x) (ch : D o ≃ S₊ 11) →
    (v : Map (D o)) → Hit (Map ∘ D) 4 v
  hit-all D d ch v = PT.map
    (λ { (m , p) → (λ z → scheme (D (fst z)) (d (fst z)) m) , sym p })
    (subst Covers (sym (ua ch)) At.covers (d o) v)
