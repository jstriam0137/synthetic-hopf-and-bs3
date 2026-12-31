{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module GraphProjection where

-- Evaluation in a product indexed by Bool commutes with path
-- operations, including the endpoint corrections.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true)
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Susp using (Susp∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
import GraphTrace

module On (X : Pointed₀) (c : isConnected 5 (typ (Ω (Susp∙ (typ (Susp∙ (typ X)))))))
  (P : Bool → Pointed₀) (a : Bool) where
  Z = P a
  Γ : Pointed₀
  Γ = ((t : Bool) → typ (P t)) , λ t → pt (P t)
  module A = GraphTrace.On.At X c Γ
  module B = GraphTrace.On.At X c Z using (module H; C; Class; Component; Witness)

  cone : A.C → B.C
  fst (fst (cone y) b) x = fst (fst y b) x a
  snd (fst (cone y) b) i = snd (fst y b) i a
  fst (snd (cone y) i) b j = fst (snd y i) b j a
  snd (snd (cone y) i) j k = snd (snd y i) j k a

  pull : A.Class → B.Class
  fst (pull f) x i j k l = fst f x i j k l a
  snd (pull f) m i j k l = snd f m i j k l a

  at : A.Component → B.Component
  fst (fst (fst (at v))) x = fst (fst (fst v)) x a
  snd (fst (fst (at v))) i = snd (fst (fst v)) i a
  snd (fst (at v)) i j = snd (fst v) i j a
  snd (at v) i x j k = snd v i x j k a

  mid : A.H.S → B.H.S
  fst (mid v t i) j k = fst (v t i) j k a
  snd (mid v t i) w j k l = snd (v t i) w j k l a

  fibre : A.H.Here → B.H.Here
  fst (fibre v i) j k = fst (v i) j k a
  snd (fibre v i) w j k l = snd (v i) w j k l a

  abstract
    natural : (y : A.C) (f : A.Class) → A.Witness y f → B.Witness (cone y) (pull f)
    natural y f (v , p , q) = mid v , cong at p , cong fibre q

module Together (X : Pointed₀) (c : isConnected 5 (typ (Ω (Susp∙ (typ (Susp∙ (typ X)))))))
  (P : Bool → Pointed₀) where
  module N = On X c P using (cone; pull; Γ)
  module M = GraphTrace.On.At X c (N.Γ true)
  module B = GraphTrace.On.At X c using (module H; Component; Witness)

  combine : (v : (i : Bool) → B.H.S (P i)) → M.H.S
  fst (combine v t i) j k a = fst (v a t i) j k
  snd (combine v t i) w j k l a = snd (v a t i) w j k l

  row : (a : (i : Bool) → B.Component (P i)) → M.Component
  fst (fst (fst (row v))) x a = fst (fst (fst (v a))) x
  snd (fst (fst (row v))) i a = snd (fst (fst (v a))) i
  snd (fst (row v)) i j a = snd (fst (v a)) i j
  snd (row v) i x j k a = snd (v a) i x j k

  fibre : (a : (i : Bool) → B.H.Here (P i)) → M.H.Here
  fst (fibre v i) j k a = fst (v a i) j k
  snd (fibre v i) w j k l a = snd (v a i) w j k l

  abstract
    natural : (y : M.C) (f : M.Class) →
      ((a : Bool) → B.Witness (P a) (N.cone a y) (N.pull a f)) → M.Witness y f
    natural y f w = combine (λ a → fst (w a)) ,
      (λ i → row λ a → fst (snd (w a)) i) , (λ i → fibre λ a → snd (snd (w a)) i)
