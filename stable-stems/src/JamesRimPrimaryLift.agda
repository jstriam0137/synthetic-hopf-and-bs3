{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module JamesRimPrimaryLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication using (join→Sphere)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ⁻; hom-botᵣ⁻')
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import HopfKernel.JamesStage using (module Cell)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import FiveSphereFactor using (five-four-square)
open import SixRimCalibration using (SameSign)

module J₂ = Cell (S₊∙ 1)
private
  module Read = J₂.LoopComparison 2 (sphereConnected 2) (isConnectedSubtr 2 1 (sphereConnected 2))

stage : Pointed₀
stage = J₂.C , P.inr (ptSn 2)

read-word : stage →∙ Ω (S₊∙ 3)
read-word = Read.cell→Ω , Read.bottom-is-suspension-unit (ptSn 2) ∙ snd (toSuspPointed (S₊∙ 2))

-- Collapse the entire bottom S². On the cone on S¹ * S¹ the map
-- traverses the meridian of the corresponding point of S³ in reverse.
collapse : stage →∙ S₊∙ 4
fst collapse (P.inl _) = south
fst collapse (P.inr x) = north
fst collapse (P.push x i) = merid (join→Sphere 1 1 x) (~ i)
snd collapse = refl

module Q = π'LES collapse

bottom : S₊∙ 2 →∙ Q.fib
fst bottom x = P.inr x , refl
snd bottom = refl

realize : Q.fib →∙ Ω (S₊∙ 3)
realize = read-word ∘∙ (fst , refl)

bottom-unit : realize ∘∙ bottom ≡ toSuspPointed (S₊∙ 2)
bottom-unit = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt Read.bottom-is-suspension-unit)

adjoint : GroupHom (π'Gr 5 (S₊∙ 3)) (π'Gr 4 (Ω (S₊∙ 3)))
fst adjoint = ST.map (botᵣ⁻ {A = S₊∙ 2} 5)
snd adjoint = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
  (λ f g → cong ST.∣_∣₂ (hom-botᵣ⁻' {A = S₊∙ 2} 4 f g)))

private
  L = π'Gr 4 (Ω (S₊∙ 3))
  U = π'Gr 4 Q.fib
  readH = π'∘∙Hom 4 read-word
  axis = Q.fib→A 4
  project = Q.A→B 4

  times-three-two : (G : Group₀) (u : fst G)
    → (pos 3 ℤ[ G ]· GroupStr._·_ (snd G) u u) ≡ pos 6 ℤ[ G ]· u
  times-three-two G u = split (op d (op d e)) ∙ cong twice (split (op d e) ∙ cong twice (split e))
    where
    op : fst G → fst G → fst G
    op = GroupStr._·_ (snd G)
    e = GroupStr.1g (snd G)
    d = op u u
    twice : fst G → fst G
    twice x = op u (op u x)
    split : (x : fst G) → op d x ≡ twice x
    split x = sym (GroupStr.·Assoc (snd G) u u x)

  triangle : (v : fst U) → fst (π'∘∙Hom 4 realize) v ≡ fst readH (fst axis v)
  triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    cong ST.∣_∣₂ (∘∙-assoc read-word (fst , refl) f)

-- Every stage representative has its own doubled lift, before applying
-- the word map to the loop space.
stage-double-lift : (x : π' 5 stage) →
  PT.∥ Σ[ v ∈ π' 5 Q.fib ] (fst axis v ≡ ·π' 4 x x) ∥₁
stage-double-lift x = Q.Ker-A→B⊂Im-fib→A 4 (·π' 4 x x)
  (IsGroupHom.pres· (snd project) x x ∙ five-four-square (fst project x))

private
  lift-generator : (b : fst L) →
    PT.∥ Σ[ v ∈ fst U ] (fst (π'∘∙Hom 4 realize) v ≡ ·π' 4 b b) ∥₁
  lift-generator b = PT.rec PT.squash₁ (λ { (x , p) → PT.map (λ { (v , q) →
    v , triangle v ∙ cong (fst readH) q ∙ IsGroupHom.pres· (snd readH) x x
      ∙ cong₂ (·π' 4) p p }) (stage-double-lift x) })
    (post-surjective 4 read-word Read.cell→Ω-connected b)

-- The cubical suspension adjoint of the actual spherical rim is a triple
-- of a class of maps into the homotopy fibre of the James cell collapse.
triple : (S₊∙ 5 →∙ Q.fib) → S₊∙ 5 →∙ Q.fib
triple f = ∙Π f (∙Π f (∙Π f (const∙ _ _)))

module Rim {F : Pointed₀} (c : F →∙ S₊∙ 3) (r : S₊∙ 6 →∙ F) (b : π' 6 F)
  (signed : SameSign (π'Gr 5 F) ST.∣ r ∣₂ (pos 6 ℤ[ π'Gr 5 F ]· b)) where
  spherical = c ∘∙ r
  north-adjoint = botᵣ⁻ {A = S₊∙ 2} 5 spherical
  private
    D = π'Gr 5 F
    post = π'∘∙Hom 5 c
    six = multₗHom (Group→AbGroup D (π'-comm 4 {A = F})) (pos 6)
    choose : SameSign D ST.∣ r ∣₂ (pos 6 ℤ[ D ]· b) → Σ[ x ∈ fst D ] (ST.∣ r ∣₂ ≡ pos 6 ℤ[ D ]· x)
    choose (inl p) = b , p
    choose (inr p) = -π' 5 b , p ∙ sym (IsGroupHom.presinv (snd six) b)

    root = choose signed
    generator = fst adjoint (fst post (fst root))
    calibration : ST.∣ north-adjoint ∣₂ ≡ pos 6 ℤ[ L ]· generator
    calibration = cong (fst adjoint) (cong (fst post) (snd root) ∙ homPresℤ· post (fst root) (pos 6))
      ∙ homPresℤ· adjoint (fst post (fst root)) (pos 6)

  primary-lift : PT.∥ Σ[ v ∈ π' 5 Q.fib ]
    (fst (π'∘∙Hom 4 realize) (pos 3 ℤ[ U ]· v) ≡ ST.∣ north-adjoint ∣₂) ∥₁
  primary-lift = PT.map (λ { (v , over) → v , homPresℤ· (π'∘∙Hom 4 realize) v (pos 3)
    ∙ cong (pos 3 ℤ[ L ]·_) over ∙ times-three-two L generator ∙ sym calibration })
    (lift-generator generator)

  pointed-primary-lift : PT.∥ Σ[ f ∈ (S₊∙ 5 →∙ Q.fib) ]
    (realize ∘∙ triple f ≡ north-adjoint) ∥₁
  pointed-primary-lift = PT.rec PT.squash₁ (λ { (v , over) → unpack v over }) primary-lift
    where
    Output = PT.∥ Σ[ f ∈ (S₊∙ 5 →∙ Q.fib) ] (realize ∘∙ triple f ≡ north-adjoint) ∥₁
    unpack : (v : π' 5 Q.fib) →
      fst (π'∘∙Hom 4 realize) (pos 3 ℤ[ U ]· v) ≡ ST.∣ north-adjoint ∣₂ → Output
    unpack = ST.elim (λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁)
      (λ f eq → PT.map (λ p → f , p) (Iso.fun ST.PathIdTrunc₀Iso eq))
