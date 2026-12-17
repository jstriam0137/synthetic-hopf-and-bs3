{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesTwoCellLift where

-- The two-cell lift in any degree with exponent two and
-- injective suspension out of S³. No co-H structure on g is needed.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (ℤ; pos)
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
  (compGroupHom; GroupEquiv→GroupHom; compGroupEquiv; invGroupEquiv)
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
  f₀ = S.∣ HopfMap ∣₂
  η = fst W.E f₀
  abstract
    coefficient : Σ[ z ∈ ℤ ] W.square ≡ (z ℤ[ W.G ]· f₀)
    coefficient = π₂S³-gen-by-HopfMap W.square

open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (distrℤ·)
open import StemThree.CyclicPower using (module Generated)
open import Cubical.Algebra.Group.Base using (Group₀)
private
  module Even (H : Group₀) (e : GroupEquiv (ℤGroup/ 2) H) (u : fst H)
    (one : fst (fst e) (1 , tt) ≡ u) (k : ℤ)
    (test : k ℤ[ H ]· u ≡ GroupStr.1g (snd H)) where
    abstract
      annihilate : (G : Group₀) (x : fst G) → pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G) →
        k ℤ[ G ]· x ≡ GroupStr.1g (snd G)
      annihilate G x two = cong (k ℤ[ G ]·_) (sym mark)
        ∙ sym (homPresℤ· send u k) ∙ cong (fst send) test ∙ pres1 (snd send)
        where
        f : GroupHom (ℤGroup/ 2) G
        f = Generated.hom G x 1 two
        send : GroupHom H G
        send = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) f
        mark : fst send u ≡ x
        mark = cong (fst f) (cong (invEq (fst e)) (sym one) ∙ retEq (fst e) (1 , tt))
          ∙ GroupStr.·IdR (snd G) x

module AtDegree (n : ℕ) where
  A₃ = π'Gr (suc n) (S₊∙ 3)
  A₄ = π'Gr (suc (suc n)) (S₊∙ 4)
  E₃ = suspMapπ'Hom {A = S₊∙ 3} (suc n)

  module Calculation (binary : (x : fst A₃) → pos 2 ℤ[ A₃ ]· x ≡ 1π' (suc (suc n)))
    (faithful : isInjective E₃) (k : ℤ) (value : W.square ≡ (k ℤ[ W.G ]· f₀)) where
    private
      even : k ℤ[ W.GΣ ]· η ≡ 1π' 4
      even = sym (homPresℤ· W.E f₀ k) ∙ cong (fst W.E) (sym value)
        ∙ W.square-suspends-to-zero

      kills : (x : fst A₃) → k ℤ[ A₃ ]· x ≡ 1π' (suc (suc n))
      kills x = Even.annihilate W.GΣ four-three η (first-at-one 0) k even A₃ x (binary x)

    D = π'Gr 2 (S₊∙ 3)
    unit₃ = S.∣ idfun∙ (S₊∙ 3) ∣₂
    degree = k ℤ[ D ]· unit₃

    -- Precomposition by g need not preserve sums. Suspend once, so
    -- precomposition by Eg is additive, then reflect zero along E₃.
    module At (g : S₊∙ (suc (suc n)) →∙ S₊∙ 3) where
      pre : fst D → fst A₃
      pre = S.map (_∘∙ g)
      E = suspMapπ'Hom {A = S₊∙ 3} 2
      by = Pre.With.At.by g (S₊∙ 4)
      post = π'∘∙Hom 2 HopfMap

      abstract
        natural : (t : fst D) → fst E₃ (pre t) ≡ fst by (fst E t)
        natural = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂ (suspend-composite-at 2 (suc n) u g)

        vanishes : pre degree ≡ 1π' (suc (suc n))
        vanishes = faithful _ (natural degree
          ∙ cong (fst by) (homPresℤ· E unit₃ k) ∙ homPresℤ· by _ k
          ∙ cong (k ℤ[ A₄ ]·_) (sym (natural unit₃))
          ∙ sym (homPresℤ· E₃ (pre unit₃) k) ∙ cong (fst E₃) (kills _) ∙ pres1 (snd E₃))

        factor : (t : fst D) → S.map (_∘∙ g) (fst post t) ≡ fst (π'∘∙Hom (suc n) HopfMap) (pre t)
        factor = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂ (∘∙-assoc HopfMap u g)

        square-null : S.∣ W.w ∘∙ g ∣₂ ≡ 1π' (suc (suc n))
        square-null = cong (S.map (_∘∙ g)) (value
          ∙ cong (k ℤ[ W.G ]·_) (cong S.∣_∣₂ (sym (∘∙-idˡ HopfMap)))
          ∙ sym (homPresℤ· post unit₃ k))
          ∙ factor degree ∙ cong (fst (π'∘∙Hom (suc n) HopfMap)) vanishes ∙ pres1 (snd (π'∘∙Hom (suc n) HopfMap))

      module Build (q : W.w ∘∙ g ≡ const∙ _ _) where
        a = sphere→Join 1 1 ∘ fst g
        null : (x : S₊ (suc (suc n))) → north ≡ fold⋁ (J.J₂.W (a x))
        null x = sym (attaching (fst g x) ∙ cong (λ u → fst u x) q)
        into : S₊ 2 → typ J.stage
        into = P.inr
        glue : (x : S₊ (suc (suc n))) → P.inl tt ≡ into (fold⋁ (J.J₂.W (a x)))
        glue x = P.push (a x)
        path : (x : S₊ (suc (suc n))) → pt J.stage ≡ P.inl tt
        path x = cong into (null x) ∙ sym (glue x)

        lift : S₊∙ (suc (suc (suc n))) →∙ J.stage
        fst lift north = pt J.stage
        fst lift south = P.inl tt
        fst lift (merid x i) = path x i
        snd lift = refl

        over : (x : S₊ (suc (suc n))) → cong (fst J.collapse) (path x) ≡ merid (fst g x)
        over x = cong-∙ (fst J.collapse) (cong into (null x)) (sym (glue x))
          ∙ sym (lUnit (merid (join→Sphere 1 1 (a x))))
          ∙ cong merid (Iso.sec (IsoSphereJoin 1 1) (fst g x))

        straight : J.collapse ∘∙ lift ≡ Pre.With.straight g
        fst (straight k) north = north
        fst (straight k) south = south
        fst (straight k) (merid x j) = over x k j
        snd (straight k) = sym (rUnit refl) k

        covers : J.collapse ∘∙ lift ≡ suspMap (suc n) g
        covers = straight ∙ Pre.With.to-normal g

    abstract
      hit : (y : fst A₃) → isInIm (J.Q.A→B (suc (suc n))) (fst E₃ y)
      hit = S.elim (λ _ → isProp→isSet T.squash₁) λ g →
        T.map (λ q → S.∣ At.Build.lift g q ∣₂ , cong S.∣_∣₂ (At.Build.covers g q))
          (Iso.fun S.PathIdTrunc₀Iso (At.square-null g))

  module Given (binary : (x : fst A₃) → pos 2 ℤ[ A₃ ]· x ≡ 1π' (suc (suc n)))
    (faithful : isInjective E₃) = Calculation binary faithful (fst coefficient) (snd coefficient)
