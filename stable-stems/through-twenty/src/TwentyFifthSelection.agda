{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyFifthSelection where

-- Read the α₁β₁ coordinate on the right axis of the fibre. Its
-- value detects the realization of a period-three lift, independently
-- of both choices involved in the definition of that lift.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.Group.Morphisms
open import GeneratedFrames using (Generated)
open import MultipleLift using (Divides)
open import PrimeTransfer using (Reduced)
open import ThreeByThree using (send; Period)
open import SaturatedKernel using (DividesKernel)
import CyclicPrimaryImage
import PrimaryLineReduction

private module TernaryRelativeLine where
  -- An order-three lift of a detected coordinate specifies a unique
  -- primary class, independently of the lift and of its representative.
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import TernaryRelativeCover using (C; Covers; module Along)
  import ScalarDivision
  open IsGroupHom

  module At {H X G : Group₀} (comm : Comm H) (c : Comm G) (f : GroupHom H G) (j : GroupHom H X)
      (covers : (x : fst G) → Covers f x)
      (square : Divides 3 j)
      (finite : Generated (Group→AbGroup G c))
      (d : GroupHom X C)
      (divide : DividesKernel 3 d)
      (vanish : (x : fst H) → isInKer f x → isInKer d (fst j x))
      (y : fst H) (order : Period 3 H y) (nz : ¬ isInKer d (fst j y)) where
    private
      module A = GroupStr (snd G)
      module B = GroupStr (snd H)
      module Z = GroupStr (snd C)
      module D = ScalarDivision.At G c 3
      r = compGroupHom j d
      abstract
        kernel : (x : fst H) → isInKer r x → D.Has (fst f x)
        kernel x t = T.rec T.squash₁ (λ { (v , q , _) → T.map
          (λ { (w , u , _) → fst f w , sym (homPresℤ· f w (pos 3)) ∙ cong (fst f) u })
          (square x v q) }) (divide (fst j x) t)

    module P = PrimaryLineReduction.At {G} c 3 (fst f y) (send {n = 3} f y order)
    module K = Torsion G c 3

    abstract
      span : P.Span
      span = Along.By.span c f covers r kernel y nz

      reduced : Reduced 3 G
      reduced = P.reduced finite span

      nonzero : ¬ isInKer f y
      nonzero t = nz (vanish y t)

      unique : (x : fst H) → Period 3 H x → fst r x ≡ fst r y → fst f x ≡ fst f y
      unique x p e = GroupTheory.·CancelR G (A.inv (fst f y))
        (cong (fst f x A.·_) (sym (presinv (snd f) y)) ∙ sym (pres· (snd f) x _)
          ∙ T.rec (A.is-set _ _) (λ { (v , t) → sym t
            ∙ reduced v (cong (fst D.P) t ∙ send {n = 3} f (x B.· B.inv y) killed) })
            (kernel (x B.· B.inv y) (pres· (snd r) x _ ∙ cong₂ Z._·_ e (presinv (snd r) y)
              ∙ Z.·InvR _))
          ∙ sym (A.·InvR _))
        where
        killed : Period 3 H (x B.· B.inv y)
        killed = pres· (snd s) x _ ∙ cong₂ B._·_ p (presinv (snd s) y
          ∙ cong B.inv order ∙ GroupTheory.inv1g H) ∙ B.·IdR _
          where
          s : GroupHom H H
          s = Torsion.scale H comm 3

    chart : GroupEquiv C K.group
    chart = CyclicPrimaryImage.Three.chart G c (fst f y) (send {n = 3} f y order)
      nonzero (P.spans span reduced)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
import Cubical.Data.Nat
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; suspFun)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import StemSeven.JamesReading using (module M)
open import RelativeMultiple using (Killed)
open import TernaryRelativeCover using (C; Covers; module U)
open import TwentyFifthCover using (G; comm; r)

import TernaryRimLine
import CubicJamesDescent
import RimReadout
import RimRetraction as Axis
import StemSeven.EtaPre as Pre
import FifthCubicBridge as B
open IsGroupHom

module Read = TernaryRimLine.Degree 20
module Desc = CubicJamesDescent.Degree 20
open Read.Read using (F; K; D; E)
open Desc using (J₂)
open TernaryRimLine using (p)
module Primary = Torsion G comm 3
V = S₊∙ 10 →∙ M.Q.fib

Upper : Type₀
Upper = (d : GroupHom F C) (y : fst F) → ¬ isInKer d y → DividesKernel 3 d
Section = Σ[ w ∈ V ] Axis.fold ∘ suspFun (fst (RimReadout.j ∘∙ w)) ≡ idfun _

module Given
  (δ : GroupHom J₂ F) (δ₀ : GroupHom (π'Gr 10 M.stage) RimReadout.H)
  (natural : (a : S₊∙ 22 →∙ S₊∙ 9) (x : π' 11 M.stage) →
    fst δ (fst (Pre.With.At.by (suspMap 21 a) M.stage) x)
    ≡ fst (Pre.With.At.by a M.Q.fib) (fst δ₀ x))
  (zero : (x : π' 11 M.stage) → isInKer p (fst δ₀ x))
  (square : Divides 3 δ) (covers : (x : fst G) → Covers r x)
  (finite : Generated (Group→AbGroup G comm)) (upper : Upper)
  (onto : isSurjective Read.shift) (triple : (v : fst Desc.A) → isInIm Desc.E (pos 2 ℤ[ Desc.A ]· v))
  (six : Killed 6 K) (col : GroupHom D C)
  (z : fst K) (three : Period 3 K z) (live : ¬ isInKer col (fst E z))
  (line : T.∥ Section ∥₁)
  (u : π' 10 (S₊∙ 4)) (hit : T.∥ Σ[ v ∈ V ] fst p ∣ v ∣₂ ≡ u ∥₁)
  (detect : (v : V) → fst p ∣ v ∣₂ ≡ u → Read.DetectsIn C ∣ v ∣₂) where
  target : V → fst F
  target v = fst (π'∘∙Hom 22 v) z

  Witness : fst G → Type₀
  Witness x = Σ[ v ∈ V ] Σ[ y ∈ fst J₂ ] (fst p ∣ v ∣₂ ≡ u)
    × (fst δ y ≡ target v) × Period 3 J₂ y × (fst r y ≡ x)
  Choice = Σ[ x ∈ fst G ] T.∥ Witness x ∥₁

  private
    module Check (base : Axis.fold north ≡ north) (w : Section)
      (v : V) (q : fst p ∣ v ∣₂ ≡ u) (y : fst J₂) (t : fst δ y ≡ target v) (a : Period 3 J₂ y) where
      module L = Read.Through δ δ₀ natural zero 2 idGroupEquiv col idGroupHom U.period
        onto base (fst w) (snd w) v (detect v q)
      module D₀ = Desc.Through 1 refl 2 (inverse 3 2 2 1 refl) triple 2 3 (inverse 3 2 2 1 refl)
        (λ h b s e → B.On.By.J.divide-ten h b s e) six L.f L.small L.products
      abstract
        active : ¬ isInKer L.f y
        active h = L.axis z live (cong (fst L.test) (sym t) ∙ h)
      module P = TernaryRelativeLine.At (π'-comm 22 {A = M.stage}) comm r δ covers square finite
        L.test (upper L.test (fst δ y) active) D₀.descend y a active
      abstract
        agrees : (v' : V) (q' : fst p ∣ v' ∣₂ ≡ u) (x : fst J₂) →
          fst δ x ≡ target v' → Period 3 J₂ x → fst r x ≡ fst r y
        agrees v' q' x t' a' = P.unique x a'
          (cong (fst L.test) t' ∙ L.same z v' (q' ∙ sym q) ∙ cong (fst L.test) (sym t))

    abstract
      unique : isProp Choice
      unique (x , m) (y , n) = Σ≡Prop (λ _ → T.squash₁) (T.rec2 (squash₂ _ _)
        (λ { (v , i , q , t , a , l) (v' , j , q' , t' , a' , l') →
          sym l ∙ T.rec2 (squash₂ _ _) (λ b w →
            Check.agrees b w v' q' j t' a' v q i t a) Axis.choose line ∙ l' }) m n)

      chosen : Choice
      chosen = T.rec unique (λ { (v , q) → T.rec unique (λ { (y , a , t) →
        fst r y , T.∣ v , y , q , t , a , refl ∣₁ })
        (square (1π' 24) (target v) (send {n = 3} (π'∘∙Hom 22 v) z three ∙ sym (pres1 (snd δ)))) }) hit

  value = fst chosen
  represents = snd chosen
  abstract
    order : Period 3 G value
    order = T.rec (squash₂ _ _) (λ { (v , y , _ , _ , a , e) →
      subst (Period 3 G) e (send {n = 3} r y a) }) represents

    nonzero : ¬ (value ≡ 1π' 25)
    nonzero k = T.rec Empty.isProp⊥ (λ { (v , y , q , t , a , e) →
      T.rec2 Empty.isProp⊥ (λ b w → Check.P.nonzero b w v q y t a (e ∙ k)) Axis.choose line }) represents

  module P = PrimaryLineReduction.At {G} comm 3 value order
  abstract
    span : P.Span
    span x = T.rec T.squash₁ (λ { (v , y , q , t , a , e) →
      T.rec2 T.squash₁ (λ b w → subst (λ u → T.∥ Σ[ n ∈ Cubical.Data.Nat.ℕ ]
        P.D.Has (P.A._·_ x (P.A.inv (pos n ℤ[ G ]· u))) ∥₁) e
        (Check.P.span b w v q y t a x)) Axis.choose line }) represents

    reduced : Reduced 3 G
    reduced = P.reduced finite span

  chart : GroupEquiv C Primary.group
  chart = CyclicPrimaryImage.Three.chart G comm value order nonzero (P.spans span reduced)
