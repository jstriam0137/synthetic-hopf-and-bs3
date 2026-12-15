{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineGeometricLift where

-- For every g : S¹¹ → S³, the suspended class Eg lifts to J₂(S²).
-- This makes the James homomorphism onto in degree thirteen.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join; join→Sphere; IsoSphereJoin)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; botᵣIso; bot□)
open import Cubical.Homotopy.Group.Pi3S2 using (π₂S³-gen-by-HopfMap)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StableStems.ClassicalLow using (first; first-at-one)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.JamesEtaLift using (module W; attaching)
import StemSeven.EtaPre as Pre
import JamesRimPrimaryLift as J

private
  open IsGroupHom
  four-three = first 0
  A₃ = π'Gr 10 (S₊∙ 3)
  A₄ = π'Gr 11 (S₊∙ 4)
  E₃ = suspMapπ'Hom {A = S₊∙ 3} 10
  f₀ = S.∣ HopfMap ∣₂
  η = fst W.E f₀
  abstract
    coefficient : Σ[ z ∈ ℤ ] W.square ≡ (z ℤ[ W.G ]· f₀)
    coefficient = π₂S³-gen-by-HopfMap W.square

module Calculation (eleven-three : GroupEquiv (ℤGroup/ 2) A₃) (faithful : isInjective E₃)
                   (k : ℤ) (value : W.square ≡ (k ℤ[ W.G ]· f₀)) where

  -- Compute only the parity of the coefficient of [ι₂,ι₂].
  abstract
    even : k ℤ[ W.GΣ ]· η ≡ 1π' 4
    even = sym (homPresℤ· W.E f₀ k) ∙ cong (fst W.E) (sym value)
      ∙ W.square-suspends-to-zero

    kills : (x : fst A₃) → k ℤ[ A₃ ]· x ≡ 1π' 11
    kills x = cong (k ℤ[ A₃ ]·_) (sym (secEq (fst e) x))
      ∙ sym (homPresℤ· u (invEq (fst e) x) k)
      ∙ cong (fst u) (all (invEq (fst e) x)) ∙ pres1 (snd u)
      where
      e : GroupEquiv W.GΣ A₃
      e = compGroupEquiv (invGroupEquiv four-three) eleven-three
      u : GroupHom W.GΣ A₃
      u = GroupEquiv→GroupHom e
      all : (y : fst W.GΣ) → k ℤ[ W.GΣ ]· y ≡ 1π' 4
      all y = cong (k ℤ[ W.GΣ ]·_) (sym (secEq (fst four-three) y))
        ∙ cases (invEq (fst four-three) y)
        where
        cases : (i : _) → k ℤ[ W.GΣ ]· fst (fst four-three) i ≡ 1π' 4
        cases (0 , tt) = cong (k ℤ[ W.GΣ ]·_) (pres1 (snd four-three)) ∙ rUnitℤ· W.GΣ k
        cases (1 , tt) = cong (k ℤ[ W.GΣ ]·_) (first-at-one 0) ∙ even
        cases (suc (suc _) , ())

  D = π'Gr 2 (S₊∙ 3)
  unit₃ = S.∣ idfun∙ (S₊∙ 3) ∣₂
  degree = k ℤ[ D ]· unit₃

  -- Precomposition by g need not preserve sums. Suspend once, so
  -- precomposition by Eg is additive, then reflect zero along E₃.
  module At (g : S₊∙ 11 →∙ S₊∙ 3) where
    pre : fst D → fst A₃
    pre = S.map (_∘∙ g)
    E = suspMapπ'Hom {A = S₊∙ 3} 2
    by = Pre.With.At.by g (S₊∙ 4)
    post = π'∘∙Hom 2 HopfMap

    abstract
      natural : (t : fst D) → fst E₃ (pre t) ≡ fst by (fst E t)
      natural = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂ (suspend-composite-at 2 10 u g)

      vanishes : pre degree ≡ 1π' 11
      vanishes = faithful _ (natural degree
        ∙ cong (fst by) (homPresℤ· E unit₃ k) ∙ homPresℤ· by _ k
        ∙ cong (k ℤ[ A₄ ]·_) (sym (natural unit₃))
        ∙ sym (homPresℤ· E₃ (pre unit₃) k) ∙ cong (fst E₃) (kills _) ∙ pres1 (snd E₃))

      factor : (t : fst D) → S.map (_∘∙ g) (fst post t) ≡ fst (π'∘∙Hom 10 HopfMap) (pre t)
      factor = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂ (∘∙-assoc HopfMap u g)

      square-null : S.∣ W.w ∘∙ g ∣₂ ≡ 1π' 11
      square-null = cong (S.map (_∘∙ g)) (value
        ∙ cong (k ℤ[ W.G ]·_) (cong S.∣_∣₂ (sym (∘∙-idˡ HopfMap)))
        ∙ sym (homPresℤ· post unit₃ k))
        ∙ factor degree ∙ cong (fst (π'∘∙Hom 10 HopfMap)) vanishes ∙ pres1 (snd (π'∘∙Hom 10 HopfMap))

    module Build (q : W.w ∘∙ g ≡ const∙ _ _) where
      a = sphere→Join 1 1 ∘ fst g
      null : (x : S₊ 11) → north ≡ fold⋁ (J.J₂.W (a x))
      null x = sym (attaching (fst g x) ∙ cong (λ u → fst u x) q)
      into : S₊ 2 → typ J.stage
      into = P.inr
      glue : (x : S₊ 11) → P.inl tt ≡ into (fold⋁ (J.J₂.W (a x)))
      glue x = P.push (a x)
      path : (x : S₊ 11) → pt J.stage ≡ P.inl tt
      path x = cong into (null x) ∙ sym (glue x)

      lift : S₊∙ 12 →∙ J.stage
      fst lift north = pt J.stage
      fst lift south = P.inl tt
      fst lift (merid x i) = path x i
      snd lift = refl

      over : (x : S₊ 11) → cong (fst J.collapse) (path x) ≡ merid (fst g x)
      over x = cong-∙ (fst J.collapse) (cong into (null x)) (sym (glue x))
        ∙ sym (lUnit (merid (join→Sphere 1 1 (a x))))
        ∙ cong merid (Iso.sec (IsoSphereJoin 1 1) (fst g x))

      straight : J.collapse ∘∙ lift ≡ Pre.With.straight g
      fst (straight k) north = north
      fst (straight k) south = south
      fst (straight k) (merid x j) = over x k j
      snd (straight k) = sym (rUnit refl) k

      covers : J.collapse ∘∙ lift ≡ suspMap 10 g
      covers = straight ∙ Pre.With.to-normal g

private
  E₄ = suspMapπ'Hom {A = S₊∙ 4} 11
  James = Ω (S₊∙ 3) →∙ Ω (S₊∙ 5)
  Agreement : James → Type₀
  Agreement h = h ∘∙ J.read-word ≡ toSuspPointed (S₊∙ 4) ∘∙ J.collapse

private
  adj : Iso (π' 12 (Ω (S₊∙ 5))) (π' 13 (S₊∙ 5))
  adj = S.setTruncIso (botᵣIso {A = S₊∙ 4} 12)
  abstract
    cancel : (x y : π' 12 (Ω (S₊∙ 5))) → Iso.fun adj x ≡ Iso.fun adj y → x ≡ y
    cancel x y e = sym (Iso.ret adj x) ∙ cong (Iso.inv adj) e ∙ Iso.ret adj y

module Lifted (eleven-three : GroupEquiv (ℤGroup/ 2) A₃) (faith : isInjective E₃)
  (onto₃ : isSurjective E₃) (onto₄ : isSurjective E₄) where
  private module Build = Calculation eleven-three faith (fst coefficient) (snd coefficient)

  abstract
    stage : isSurjective (J.Q.A→B 11)
    stage y = T.rec T.squash₁ (λ { (v , e) → subst (isInIm (J.Q.A→B 11)) e (up v) })
      (onto₃ y)
      where
      up : (v : fst A₃) → isInIm (J.Q.A→B 11) (fst E₃ v)
      up = S.elim (λ _ → isProp→isSet T.squash₁) λ g →
        T.map (λ q → S.∣ Build.At.Build.lift g q ∣₂ , cong S.∣_∣₂ (Build.At.Build.covers g q))
          (Iso.fun S.PathIdTrunc₀Iso (Build.At.square-null g))

  module On (h : James) (p : Agreement h) where
    module F = π'LES h
    private
      unit = toSuspPointed (S₊∙ 4)
      entry = π'∘∙Hom 11 unit
      read = π'∘∙Hom 11 J.read-word
      abstract
        triangle : (z : π' 12 J.stage) → fst (F.A→B 11) (fst read z) ≡ fst entry (fst (J.Q.A→B 11) z)
        triangle = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂
          (sym (∘∙-assoc h J.read-word u) ∙ cong (_∘∙ u) p ∙ ∘∙-assoc unit J.collapse u)

        agree : (v : fst A₄) → fst E₄ v ≡ Iso.fun adj (fst entry v)
        agree = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 11 u)

    abstract
      onto : isSurjective (F.A→B 11)
      onto y = T.rec T.squash₁ step (onto₄ (Iso.fun adj y))
        where
        step : Σ[ v ∈ fst A₄ ] fst E₄ v ≡ Iso.fun adj y → isInIm (F.A→B 11) y
        step (v , e) = T.map send (stage v)
          where
          send : Σ[ w ∈ π' 12 J.stage ] fst (J.Q.A→B 11) w ≡ v →
            Σ[ c ∈ π' 12 (Ω (S₊∙ 3)) ] fst (F.A→B 11) c ≡ y
          send (w , r) = fst read w , triangle w ∙ cong (fst entry) r
            ∙ cancel (fst entry v) y (sym (agree v) ∙ e)

      faithful : isInjective (F.fib→A 10)
      faithful x r = T.rec (S.squash₂ _ _) (λ { (y , e) → sym e
        ∙ F.Im-A→B⊂Ker-B→fib 10 y (onto y) }) (F.Ker-fib→A⊂Im-B→fib 10 x r)

import LowDescent
import LowClassification
open Lifted LowClassification.eleven-three LowDescent.Four.faithful
  LowDescent.Four.onto LowDescent.Five.onto public using (stage; module On)
