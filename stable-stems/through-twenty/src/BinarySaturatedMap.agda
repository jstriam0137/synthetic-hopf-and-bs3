{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinarySaturatedMap where

-- Reading a dyadic component by a finite target. If every label
-- occurs and the upper bound is sharp, the reader is faithful.
-- The target exponent and the whole chart then pull back across
-- any map inducing a bijection on primary components.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (BijectionIsoToGroupEquiv; invGroupEquiv; compGroupHom; compGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (send; Period)
open import BoundedSuspension using (Bounded)
open import FiniteKernelLift using (Family)
open import KernelLabels using (Reach; restricted)
open import BinarySaturation using (Part; module At)
open import BinaryBounds using (Upper)
open import DyadicScale using (doubles)
import FullFiniteImage
import BinaryReach

Faithful : {G H : Group₀} → GroupHom G H → Type₀
Faithful {G} f = (k : ℕ) (x : fst G) → Period (2 ^ k) G x → isInKer f x → x ≡ GroupStr.1g (snd G)

Reads : {G H : Group₀} → GroupHom G H → Type₀
Reads {H = H} f = Faithful f × ((y : fst H) → Reach f y)

module By {G H : Group₀} (c : Comm G) (f : GroupHom G H)
  (r : ℕ) (exp : (y : fst H) → Period (2 ^ r) H y) where

  module Count (m : ℕ) (b : Family m (fst H)) (upper : Upper {G} m c)
      (finite : Bounded G) (onto : isSurjective f) where
    private
      d : Part G → fst H
      d x = fst f (fst x)

      abstract
        reach : (y : fst H) → Reach f y
        reach y = BinaryReach.lift c f r y (exp y) (onto y) finite

        cover : (i : Fin m) → T.∥ Σ[ x ∈ Part G ] d x ≡ fst b i ∥₁
        cover i = T.map (λ { (v , t , k , p) → (v , T.∣ k , doubles G k v ∙ p ∣₁) , t }) (reach (fst b i))

      module D = FullFiniteImage.At d (isSetΣ (GroupStr.is-set (snd G)) (λ _ → isProp→isSet T.squash₁))
        (At.bound c m upper) b cover

    abstract
      reads : Reads f
      fst reads k x a t = cong fst (D.injective (x , T.∣ k , doubles G k x ∙ a ∣₁)
        (_ , T.∣ 0 , refl ∣₁) (t ∙ sym (IsGroupHom.pres1 (snd f))))
      snd reads = reach

  module With (read : Reads f) where
    module X = Torsion G c (2 ^ r)
    h = restricted c f r
    abstract
      period : (k : ℕ) (x : fst G) → Period (2 ^ k) G x → Period (2 ^ r) G x
      period k x t = fst read k _ (send {n = 2 ^ k} X.scale x t)
        (homPresℤ· f x (pos (2 ^ r)) ∙ exp _)

      mono : isInjective h
      mono (x , p) t = kerGroup≡ X.scale (fst read r x p t)

      onto : isSurjective h
      onto y = T.map (λ { (x , p , k , t) → (x , period k x t) , p }) (snd read y)

    chart : GroupEquiv H X.group
    chart = invGroupEquiv (BijectionIsoToGroupEquiv (bijIso h mono onto))

    abstract
      value : (x : fst H) → fst f (fst (fst (fst chart) x)) ≡ x
      value = secEq (fst (BijectionIsoToGroupEquiv (bijIso h mono onto)))

    module Along {V : Group₀} (t : Comm V) (u : GroupHom V G) (bounded : Bounded V)
        (kernel : Faithful u)
        (hit : (k : ℕ) (x : fst G) → Period (2 ^ k) G x → isInIm u x) where
      abstract
        reads : Reads (compGroupHom u f)
        fst reads k x p e = kernel k x p (fst read k _ (send {n = 2 ^ k} u x p) e)
        snd reads y = T.rec T.squash₁ (λ { (x , e , k , p) →
          T.map (λ { (v , q , j , w) → v , cong (fst f) q ∙ e , j , w })
            (BinaryReach.lift t u k x p (hit k x p) bounded) }) (snd read y)
