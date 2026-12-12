{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedRestrictionDataFillerComparison where

-- A cell comparison is the top projection of a comparison between
-- complete free-top fillers. Its actual lift is retained for coherent
-- program changes; no fixed-top filling space is called contractible.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙; cong-∙∙-filler)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Foundations.NormalizedKan as Kan
import Hopf.Foundations.DependentFillerCoherence as Complete

private
  variable ℓX ℓS ℓT ℓA ℓB ℓE : Level

Fillers : {A : Type ℓA} {a b c : A} → a ≡ b → b ≡ c → Type ℓA
Fillers {a = a} p q = Complete.Complete.Filler (λ k → a ≡ q k) p

abstract
  fillersContractible : {A : Type ℓA} {a b c : A} (p : a ≡ b) (q : b ≡ c) →
    isContr (Fillers p q)
  fillersContractible {a = a} p q = Complete.Complete.contractible (λ k → a ≡ q k) p


mapFiller : {A : Type ℓA} {B : Type ℓB} (f : A → B)
  {a b c : A} {p : a ≡ b} {q : b ≡ c} →
  Fillers p q → Fillers (cong f p) (cong f q)
mapFiller f (top , square) = cong f top , (λ k → cong f (square k))

ordinary : {A : Type ℓA} {a b c : A} (p : a ≡ b) (q : b ≡ c) → Fillers p q
ordinary p q = p ∙ q , compPath-filler p q

ordinaryLift : {A : Type ℓA} {B : Type ℓB} (g : A → B)
  {a b c : A} (p : a ≡ b) (q : b ≡ c) →
  mapFiller g (ordinary p q) ≡ ordinary (cong g p) (cong g q)
ordinaryLift g p q j = cong-∙ g p q j ,
  (λ k i → cong-∙∙-filler g refl p q k j i)

module Structure {X : Type ℓX} {S : Type ℓS} {E : Type ℓE}
  (unit : X → S) (constant : X → E) where
  module N = Kan.Structure unit constant

  changeRight : {a b c : N.Map} (p : a ≡ b) {q r : b ≡ c} →
    q ≡ r → Fillers p q → Fillers p r
  changeRight {a = a} p edge (top , square) = top , λ k i → outS (N.compose
    {φ = k ∨ ~ k ∨ i ∨ ~ i}
    (λ l → λ { (k = i0) → p i
               ; (k = i1) → top i
               ; (i = i0) → a
               ; (i = i1) → edge l k }) (inS (square k i)))

  source : {A : Type ℓA} (f : A → N.Map) {a b c : A}
    (p : a ≡ b) (q : b ≡ c) (local : f b ≡ f c) → Fillers (cong f p) local
  source f p q local = N.concatenate (cong f p) local , N.concatenateFill (cong f p) local

  target : {A : Type ℓA} (f : A → N.Map) {a b c : A}
    (p : a ≡ b) (q : b ≡ c) (local : f b ≡ f c)
    (localAgrees : local ≡ cong f q) → Fillers (cong f p) local
  target f p q local localAgrees =
    changeRight (cong f p) (sym localAgrees) (mapFiller f (ordinary p q))

  abstract
    fillerComparison : {A : Type ℓA} (f : A → N.Map) {a b c : A}
      (p : a ≡ b) (q : b ≡ c) (local : f b ≡ f c)
      (localAgrees : local ≡ cong f q) → source f p q local ≡ target f p q local localAgrees
    fillerComparison f {a = a} p q local localAgrees =
      Complete.Complete.compare (λ k → f a ≡ local k) (cong f p)
        (source f p q local) (target f p q local localAgrees)


  comparison : {A : Type ℓA} (f : A → N.Map) {a b c : A}
    (p : a ≡ b) (q : b ≡ c) (local : f b ≡ f c)
    (localAgrees : local ≡ cong f q) →
    N.concatenate (cong f p) local ≡ cong f (p ∙ q)
  comparison f p q local localAgrees = cong fst (fillerComparison f p q local localAgrees)

  targetProgramPath : {A : Type ℓA} {B : Type ℓB}
    (g : A → B) (f : B → N.Map) {a b c : A}
    (p : a ≡ b) (q : b ≡ c) (local : f (g b) ≡ f (g c))
    (localAgrees : local ≡ cong (λ x → f (g x)) q) →
    target (λ x → f (g x)) p q local localAgrees
    ≡ target f (cong g p) (cong g q) local localAgrees
  targetProgramPath g f p q local localAgrees =
    cong (changeRight (cong (λ x → f (g x)) p) (sym localAgrees))
      (cong (mapFiller f) (ordinaryLift g p q))

  abstract
    programNaturalityLift : {A : Type ℓA} {B : Type ℓB}
      (g : A → B) (f : B → N.Map) {a b c : A}
      (p : a ≡ b) (q : b ≡ c) (local : f (g b) ≡ f (g c))
      (localAgrees : local ≡ cong (λ x → f (g x)) q) →
      fillerComparison (λ x → f (g x)) p q local localAgrees
      ≡ fillerComparison f (cong g p) (cong g q) local localAgrees
        ∙ sym (targetProgramPath g f p q local localAgrees)
    programNaturalityLift g f {a = a} p q local localAgrees =
      Complete.Complete.comparePaths (λ k → f (g a) ≡ local k)
        (cong (λ x → f (g x)) p)
        (source (λ x → f (g x)) p q local)
        (target (λ x → f (g x)) p q local localAgrees) _ _


  abstract
    programNaturality : {A : Type ℓA} {B : Type ℓB}
      (g : A → B) (f : B → N.Map) {a b c : A}
      (p : a ≡ b) (q : b ≡ c) (local : f (g b) ≡ f (g c))
      (localAgrees : local ≡ cong (λ x → f (g x)) q) →
      comparison (λ x → f (g x)) p q local localAgrees
      ≡ comparison f (cong g p) (cong g q) local localAgrees
        ∙ cong (cong f) (sym (cong-∙ g p q))
    programNaturality g f p q local localAgrees =
      cong (cong fst) (programNaturalityLift g f p q local localAgrees)
      ∙ cong-∙ fst (fillerComparison f (cong g p) (cong g q) local localAgrees)
          (sym (targetProgramPath g f p q local localAgrees))

module Precompose {X : Type ℓX} {S : Type ℓS} {T : Type ℓT} {E : Type ℓE}
  (unit : X → S) (pre : S → T) (constant : X → E) where
  module Before = Structure (λ x → pre (unit x)) constant
  module After = Structure unit constant
  module P = Kan.Precompose unit pre constant

  abstract
    inputNaturalityLift : {A : Type ℓA} (f : A → Before.N.Map)
      {a b c : A} (p : a ≡ b) (q : b ≡ c)
      (local : f b ≡ f c) (localAgrees : local ≡ cong f q) →
      cong (mapFiller P.map) (Before.fillerComparison f p q local localAgrees)
      ≡ After.fillerComparison (λ a → P.map (f a)) p q
          (cong P.map local) (cong (cong P.map) localAgrees)
    inputNaturalityLift f {a = a} p q local localAgrees =
      Complete.Complete.comparePaths (λ k → P.map (f a) ≡ P.map (local k))
        (cong (λ a → P.map (f a)) p)
        (After.source (λ a → P.map (f a)) p q (cong P.map local))
        (After.target (λ a → P.map (f a)) p q (cong P.map local)
          (cong (cong P.map) localAgrees)) _ _


  abstract
    inputNaturality : {A : Type ℓA} (f : A → Before.N.Map)
      {a b c : A} (p : a ≡ b) (q : b ≡ c)
      (local : f b ≡ f c) (localAgrees : local ≡ cong f q) →
      cong (cong P.map) (Before.comparison f p q local localAgrees)
      ≡ After.comparison (λ a → P.map (f a)) p q
          (cong P.map local) (cong (cong P.map) localAgrees)
    inputNaturality f p q local localAgrees =
      cong (cong fst) (inputNaturalityLift f p q local localAgrees)
