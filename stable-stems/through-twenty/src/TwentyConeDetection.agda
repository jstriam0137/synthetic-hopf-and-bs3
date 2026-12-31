{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyConeDetection where

-- Retain the representative when projecting through the tower. Its
-- detection depends only on the restriction to the bottom sphere.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T

private module TodaFixedRightShift where
  -- A left translate of a triple Toda value can be realized without
  -- changing the chosen right nullhomotopy, even before truncating.
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.GroupoidLaws using (rUnit; symDistr; assoc; rCancel; lCancel; lUnit)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  import TodaIndeterminacy
  import StemSeven.EtaPre as P
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Algebra.Group.Morphisms using (isSurjective)
  open ST using (∣_∣₂)

  private
    cancel : {X : Type₀} {x y : X} (p : x ≡ y) (r : y ≡ y) → sym (p ∙ sym r) ∙ p ≡ r
    cancel p r = cong (_∙ p) (symDistr p (sym r)) ∙ sym (assoc r (sym p) p)
      ∙ cong (r ∙_) (lCancel p) ∙ sym (rUnit r)

  module Along {m n : ℕ} {C D : Pointed₀} (f : C →∙ D)
    (g : S₊∙ (suc n) →∙ C) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
    module A = TodaIndeterminacy.Spheres f g h

    module Y = GroupStr (snd (π'Gr (suc m) D))
    pre = P.With.At.by h D

    abstract
      shift : (p : A.Triple.Left) (q : A.Triple.Right) (u : A.Left) →
        Σ[ p′ ∈ A.Triple.Left ] A.Triple.value p′ q ≡ fst pre ∣ u ∣₂ Y.· A.Triple.value p q
      shift p q u = p ∙ sym r , A.compare (p ∙ sym r) q
        ∙ cong ∣_∣₂ (A.difference p (p ∙ sym r) q q
          ∙ cong₂ (A.translate (A.K.representative p q))
            (cong A.L.map (cancel p r) ∙ Iso.sec A.L.comparison u)
            (cong A.R.map (lCancel q) ∙ A.R.unit))
        ∙ cong₂ Y._·_ (cong ∣_∣₂ (cong (u ∘∙_) (P.With.to-normal h)))
          (cong (A.K.value (p , q) Y.·_) (cong ∣_∣₂ (snd (post∘∙ _ f))) ∙ Y.·IdR _ ∙ sym (A.compare p q))
        where
        r : const∙ (S₊∙ (suc n)) D ≡ const∙ (S₊∙ (suc n)) D
        r = Iso.inv A.L.comparison u

      kill : isSurjective pre → T.∥ A.Triple.Left ∥₁ → (q : A.Triple.Right) →
        T.∥ Σ[ p ∈ A.Triple.Left ] A.Triple.value p q ≡ Y.1g ∥₁
      kill onto a q = T.rec T.squash₁ step a
        where
        step : (p : A.Triple.Left) → T.∥ Σ[ p′ ∈ A.Triple.Left ] A.Triple.value p′ q ≡ Y.1g ∥₁
        step p = T.rec T.squash₁ (λ v → alter (fst v) (snd v)) (onto (Y.inv x))
          where
          x : fst (π'Gr (suc m) D)
          x = A.Triple.value p q
          alter : (y : fst (π'Gr (suc n) D)) → fst pre y ≡ Y.inv x →
            T.∥ Σ[ p′ ∈ A.Triple.Left ] A.Triple.value p′ q ≡ Y.1g ∥₁
          alter = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ u e →
            T.∣ fst (shift p q u) , snd (shift p q u) ∙ cong (Y._· x) e ∙ Y.·InvL x ∣₁

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import DyadicPowers using (module Op; dyadic)
open import DivisibleKernel using (Divides; module Split)
open import StableTower
open import KappaNuSquare using (X)
open import TwentyBinary using (K; L; twice)
open import TwentyBinaryChart using (module P)
open import HopfWitnesses using (η₆₀; suspended)
open import NuStarNu using (ν₆₂; nu63)
open import TwentyConeRepresentative using (module At; Track; S; Member)

import RhoEtaReading
import MooreEtaNuReading
import MooreEtaCone
import StableTimeline
import TwentySurvival
import TwentyFourfold
import FourteenMooreAxes
import LiftRepresentatives
import AdamsDoubleReadout as Read
open ST using (∣_∣₂)
open IsGroupHom

Primitive : fst X → Type₀
Primitive x = ¬ (dyadic K 2 (fst P.binary x) ≡ Op.1g K)

private
  module Q = Split K L X P.chart using (divides)
  abstract
    divides : Divides P.binary
    divides = Q.divides λ x → T.∣ invEq (fst twice) x ,
      Σ≡Prop (λ _ → T.squash₁) (cong fst (secEq (fst twice) x)) ∣₁

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (t₄; module B₀; module B₁; module B₂; X₃; o₃; module B₃; module C₃; X₄; o₄; module R₄′; h₁)
  private module F = TwentyFourfold.Over t using (module Given; a₄)
  module U = TwentySurvival.For P.binary divides t
  module A = FourteenMooreAxes.Over t using (Early; both)
  down = B₀.S.projection ∘∙ (B₁.S.projection ∘∙ B₂.S.projection)
  base = ∣ o₃ (5 , tt) ∣₂
  Signal : (S₊∙ 60 →∙ X₃) → Type₀
  Signal u = Read.At.Reads 58 u base

  private
    abstract
      transport-down : (v : S₊∙ 66 →∙ X₃) → fst U.f₃ ∣ v ∣₂ ≡ fst P.binary ∣ down ∘∙ v ∣₂
      transport-down v = cong (fst P.binary) (cong ∣_∣₂ (sym
        (∘∙-assoc B₀.S.projection (B₁.S.projection ∘∙ B₂.S.projection) v
         ∙ cong (B₀.S.projection ∘∙_) (∘∙-assoc B₁.S.projection B₂.S.projection v))))

      four : (v : S₊∙ 66 →∙ X₄) → Read.At.Reads 64 v F.a₄ →
        ¬ (dyadic K 2 (fst U.f₄ ∣ v ∣₂) ≡ Op.1g K)
      four v nz z = T.rec Empty.isProp⊥ (λ { (w , hit , e) →
        T.rec Empty.isProp⊥ (λ { (u , live , a) → live (U.sees ∣ u ∣₂
          (cong (fst U.f₅) a ∙ pres· (snd U.f₅) ∣ w ∣₂ ∣ w ∣₂
            ∙ cong (Op.twice K) (cong (fst U.f₄) e ∙ pres· (snd U.f₄) ∣ v ∣₂ ∣ v ∣₂) ∙ z)) })
          (U.D.step₅ w hit) }) (U.D.step₄ v nz)

  module AtTrack (r : Track) (b : At.D r →∙ X₃) where
    module R = MooreEtaNuReading.On η₆₀ ν₆₂ r
    module C = At.Along r b
    module D = C.Post down
    module V = At.Along r (down ∘∙ b) using (bottom; value)
    abstract
      detects : Signal C.bottom → (q : R.M.Right) → Primitive ∣ V.value q ∣₂
      detects s q z = T.rec Empty.isProp⊥ (λ { (v , e) → T.rec Empty.isProp⊥
        (λ { ((y , a) , _) → four y
          (R.Given.reads o₃ b suspended nu63 (o₄ (8 , tt)) (R₄′.incidence (snd t₄) (8 , tt)) q y a s)
          (cong (dyadic K 2) (cong (fst U.f₃) (cong ∣_∣₂ a) ∙ transport-down (C.value q)
            ∙ cong (fst P.binary) (cong ∣_∣₂ (sym (D.evaluate q)))) ∙ z) })
        (LiftRepresentatives.Along.realize 65 B₃.S.projection (C.value q) v e) })
        (C₃.all 65 tt ∣ C.value q ∣₂)

  Output : (S₊∙ 60 →∙ X₃) → (r : Track) → At.M.Right r → Type₀
  Output u r q = T.∥ Σ[ b ∈ (At.D r →∙ S) ] (∣ At.Along.bottom r b ∣₂ ≡ ∣ down ∘∙ u ∣₂)
    × Primitive ∣ At.Along.value r b q ∣₂ ∥₁

  module AtInput (s : A.Early) where
    open F.Given s
    module AtNull (l : J.Left) (r : J.Right) where
      open Outer l r renaming (module U to Cone)
      abstract
        obtain-one : (p : B.Left) (q : R.M.Right) → Output u r q
        obtain-one p q = T.∣ down ∘∙ b , cong ∣_∣₂ (M.D.restrict ∙ cong (down ∘∙_) restrict) ,
          M.detects (subst Signal (sym restrict) (fst (snd s))) q ∣₁
          where
          b : At.D r →∙ X₃
          b = B.extension p
          module M = AtTrack r b
          module V = M.V
          restrict : M.C.bottom ≡ u
          restrict = cong (_∘∙ MooreEtaCone.C.quotient) (Cone.A.specified-extension-codomain w p)
            ∙ MooreEtaCone.C.specified-extension-codomain u l

        produce : (q : R.M.Right) → J.value l r ≡ 1π' 62 → Output u r q
        produce q e = T.rec T.squash₁ (λ p → obtain-one p q) (extend e)

    abstract
      exists : (r : Track) (q : At.M.Right r) → Output u r q
      exists r q = T.rec T.squash₁ (λ { (l , e) → AtNull.produce l r q e })
        (TodaFixedRightShift.Along.kill u MooreEtaCone.two η₆₀ (RhoEtaReading.Over.onto t) left r)
