{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeEta where

-- The two-cell complex Cη₂ has reduced cells in dimensions two and four.
-- Its fourth suspension has a cyclic cohomotopy group of order twelve
-- with target S⁵. The top-cell generator is the marked quaternionic ν.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq; invEquiv; compEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm; inj-·sm)
open import Cubical.Data.Nat.Mod using (<→mod≡id)
open import Cubical.Data.Nat.Order using (<-·ʳ)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; isConnectedPathSⁿ)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙; congSuspEquiv; ΩSuspAdjointIso)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; compGroupEquiv; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Exact using (IsExact; im∈ker; ker∈im)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙)
import HopfInvariantOne.Geometry.SuspensionCofiber as Suspension
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.Cyclic120 as Cyclic
import StemThree.CyclicPower as Power
import StemSeven.EtaPre as Pre
open import Puppe

private
  open IsGroupHom

  -- A map of marked groups of order two carrying one to one is injective.
  binary : {G H : Group₀} (a : GroupEquiv (ℤGroup/ 2) G)
    (b : GroupEquiv (ℤGroup/ 2) H) (f : GroupHom G H)
    → fst f (fst (fst a) (1 , tt)) ≡ fst (fst b) (1 , tt)
    → isInjective f
  binary {G} {H} a b f p x q = sym (A.generates x)
    ∙ sym (homPresℤ· (GroupEquiv→GroupHom a) (1 , tt) (pos k))
    ∙ cong (fst (fst a)) (sym (retEq (fst b) (pos k ℤ[ ℤGroup/ 2 ]· (1 , tt)))
      ∙ cong (invEq (fst b)) (homPresℤ· (GroupEquiv→GroupHom b) (1 , tt) (pos k)
        ∙ cong (pos k ℤ[ H ]·_) (sym p) ∙ sym (homPresℤ· f A.generator (pos k))
        ∙ cong (fst f) (A.generates x) ∙ q ∙ sym (pres1 (snd b)))
      ∙ retEq (fst b) (0 , tt))
    ∙ pres1 (snd a)
    where
    module A = Cyclic.Chart 1 G a
    k = fst (invEq (fst a) x)

  -- If the kernel is the image of the involution, halving the order
  -- preserves the chosen generator. No splitting of the sequence is used.
  module Half {A G H : Group₀} (a : GroupEquiv (ℤGroup/ 2) A)
    (b : GroupEquiv (ℤGroup/ 24) G) (f : GroupHom A G) (g : GroupHom G H)
    (exact : IsExact f g) (onto : isSurjective g)
    (mark : fst f (fst (fst a) (1 , tt)) ≡ pos 12 ℤ[ G ]· fst (fst b) (1 , tt)) where
    private
      module A = Cyclic.Chart 1 A a
      module G = Cyclic.Chart 23 G b
      module H = GroupStr (snd H)
      x = G.generator
      y = fst g x

      abstract
        period : pos 12 ℤ[ H ]· y ≡ H.1g
        period = sym (homPresℤ· g x (pos 12))
          ∙ im∈ker (exact _) PT.∣ A.generator , mark ∣₁

        kernel : (z : fst G) → isInKer g z → pos 2 ℤ[ G ]· z ≡ GroupStr.1g (snd G)
        kernel z e = PT.rec (GroupStr.is-set (snd G) _ _)
          (λ { (w , p) → cong (pos 2 ℤ[ G ]·_) (sym p)
            ∙ sym (homPresℤ· f w (pos 2)) ∙ cong (fst f) (A.period w) ∙ pres1 (snd f) })
          (ker∈im (exact z) e)

      module P = Power.Generated H y 11 period
      one : fst P.hom (1 , tt) ≡ y
      one = H.·IdR y

      inject : isInjective P.hom
      inject (k , p) e = toℕ-injective {k = 12} (inj-·sm {l = k} {m = 1} {n = 0}
        (sym (<→mod≡id (k · 2) 24 (<-·ʳ {k = 1} (<ᵗ→< {n = k} {m = 12} p)))
         ∙ G.detect (k · 2) (cong (λ n → pos n ℤ[ G ]· x) (·-comm k 2)
           ∙ multiply G x 2 k ∙ kernel _ (homPresℤ· g x (pos k) ∙ e))))

      lift : (z : fst G) → isInIm P.hom (fst g z)
      lift z = PT.∣ pos k ℤ[ ℤGroup/ 12 ]· (1 , tt) ,
        homPresℤ· P.hom (1 , tt) (pos k) ∙ cong (pos k ℤ[ H ]·_) one
        ∙ sym (homPresℤ· g x (pos k)) ∙ cong (fst g) (G.generates z) ∣₁
        where k = fst (invEq (fst b) z)

      bij : BijectionIso (ℤGroup/ 12) H
      BijectionIso.fun bij = P.hom
      BijectionIso.inj bij = inject
      BijectionIso.surj bij z = PT.rec PT.squash₁
        (λ { (w , p) → subst (isInIm P.hom) p (lift w) }) (onto z)

    chart : GroupEquiv (ℤGroup/ 12) H
    chart = BijectionIsoToGroupEquiv bij

    at-one : fst (fst chart) (1 , tt) ≡ fst g (fst (fst b) (1 , tt))
    at-one = one

-- Identify the concrete cone on η₅ with Σ³Cη₂. The library suspension
-- on homotopy groups uses a normalized representative at the south pole.
Cη : Pointed₀
Cη = cofib∙ (fst HopfMap)

private
  Σₚ : Pointed₀ → Pointed₀
  Σₚ X = Susp∙ (typ X)

  X = Σₚ (Σₚ (Σₚ Cη))

  raise : {A B : Pointed₀} → A ≃∙ B → Σₚ A ≃∙ Σₚ B
  raise e = congSuspEquiv (fst e) , refl

  abstract
    step : {m n : ℕ} (f : S₊∙ (suc m) →∙ S₊∙ (suc n))
      → cofib∙ (fst (suspMap m f)) ≃∙ Σₚ (cofib∙ (fst f))
    step {m} {n} f = subst
      (λ (h : S₊∙ (suc (suc m)) →∙ S₊∙ (suc (suc n))) → cofib∙ (fst h) ≃∙ Σₚ (cofib∙ (fst f)))
      (Pre.With.to-normal f) (Suspension.Construction.equivalence (fst f))

Σ⁴Cη : Pointed₀
Σ⁴Cη = Σₚ X

private
  -- The sequence [S⁷,S⁵] → [S⁸,S⁵] → [Σ⁴Cη₂,S⁵] → [S⁶,S⁵] → [S⁷,S⁵]
  -- uses the adjunction [ΣX,S⁵] ≅ [X,ΩS⁵]. Keep the marked sphere
  -- calculations as parameters so the proofs compute only on the cone.
  module Marked (α : S₊∙ 6 →∙ S₊∙ 5) (β : S₊∙ 7 →∙ S₊∙ 5) (γ : S₊∙ 8 →∙ S₊∙ 5)
    (e₁ : GroupEquiv (ℤGroup/ 2) (π'Gr 5 (S₊∙ 5)))
    (e₂ : GroupEquiv (ℤGroup/ 2) (π'Gr 6 (S₊∙ 5)))
    (e₃ : GroupEquiv (ℤGroup/ 24) (π'Gr 7 (S₊∙ 5)))
    (p₁ : fst (fst e₁) (1 , tt) ≡ ∣ α ∣₂)
    (p₂ : fst (fst e₂) (1 , tt) ≡ ∣ β ∣₂)
    (p₃ : fst (fst e₃) (1 , tt) ≡ ∣ γ ∣₂)
    (square : ∣ α ∘∙ suspMap 5 α ∣₂ ≡ ∣ β ∣₂)
    (cube : ∣ β ∘∙ suspMap 6 (suspMap 5 α) ∣₂ ≡ pos 12 ℤ[ π'Gr 7 (S₊∙ 5) ]· ∣ γ ∣₂)
    (comparison : cofib∙ (fst α) ≃∙ X) where
    module L = Loops (S₊∙ 5)
    module S = Spheres (S₊∙ 4)
    module E = L.Sequence α
    one = compGroupEquiv e₁ (S.sphere 4)
    two = compGroupEquiv e₂ (S.sphere 5)
    three = compGroupEquiv e₃ (S.sphere 6)

    abstract
      η-image : fst (fst one) (1 , tt) ≡ fst (fst (S.sphere 4)) ∣ α ∣₂
      η-image = cong (fst (fst (S.sphere 4))) p₁

      η²-image : fst (fst two) (1 , tt) ≡ fst (fst (S.sphere 5)) ∣ β ∣₂
      η²-image = cong (fst (fst (S.sphere 5))) p₂

      ν-image : fst (fst three) (1 , tt) ≡ fst (fst (S.sphere 6)) ∣ γ ∣₂
      ν-image = cong (fst (fst (S.sphere 6))) p₃

      -- The rightmost arrow sends η to η². Exactness then forces all
      -- maps out of the cone to factor through the collapse, up to truncation.
      attach-η : fst E.attach (fst (fst one) (1 , tt)) ≡ fst (fst two) (1 , tt)
      attach-η = cong (fst E.attach) η-image ∙ S.natural 5 4 α α
        ∙ cong (fst (fst (S.sphere 5)))
          (cong ∣_∣₂ (cong (α ∘∙_) (Pre.With.to-normal α)) ∙ square)
        ∙ sym η²-image

      collapse-onto : isSurjective E.collapse
      collapse-onto z = ker∈im (E.at-cone z) (binary one two E.attach attach-η (fst E.restrict z)
        (im∈ker (E.at-bottom _) PT.∣ z , refl ∣₁))

      -- The other arrow sends η² to η³ = 12ν.
      suspended-η² : fst E.suspended (fst (fst two) (1 , tt))
        ≡ pos 12 ℤ[ L.H (S₊∙ 7) ]· fst (fst three) (1 , tt)
      suspended-η² = cong (fst E.suspended) η²-image
        ∙ cong (λ g → fst (L.pull g) (fst (fst (S.sphere 5)) ∣ β ∣₂))
          (Pre.With.to-normal α)
        ∙ S.natural 6 5 (suspMap 5 α) β
        ∙ cong (fst (fst (S.sphere 6)))
          (cong ∣_∣₂ (cong (β ∘∙_) (Pre.With.to-normal (suspMap 5 α))) ∙ cube)
        ∙ homPresℤ· (GroupEquiv→GroupHom (S.sphere 6)) ∣ γ ∣₂ (pos 12)
        ∙ cong (pos 12 ℤ[ L.H (S₊∙ 7) ]·_) (sym ν-image)

    module Q = Half two three E.suspended E.collapse E.at-top collapse-onto suspended-η²

    module A = Suspended X (S₊∙ 5)

    -- This fixes the orientation of the top cell by transport from Cη₅.
    top : X →∙ S₊∙ 7
    top = connecting∙ (fst α) ∘∙ ≃∙map (invEquiv∙ comparison)

    collapse : Σ⁴Cη →∙ S₊∙ 8
    collapse = suspFun∙ (fst top)

    cohomotopy : Group₀
    cohomotopy = A.group

    classes : fst cohomotopy ≡ Maps Σ⁴Cη (S₊∙ 5)
    classes = refl

    chart : GroupEquiv (ℤGroup/ 12) cohomotopy
    chart = compGroupEquiv Q.chart (A.change comparison)

    abstract
      image-of-one : fst (fst chart) (1 , tt) ≡ ∣ γ ∘∙ collapse ∣₂
      image-of-one = cong (fst (fst (A.change comparison)))
          (Q.at-one ∙ cong (fst E.collapse) ν-image)
        ∙ cong (fst (fst A.adjunction)) (cong ∣_∣₂
            (∘∙-assoc (Iso.inv (ΩSuspAdjointIso {A = S₊∙ 7}) γ)
              (connecting∙ (fst α)) (≃∙map (invEquiv∙ comparison))))
        ∙ A.natural top γ

-- Restriction for the cone used in ⟨ν,η,ν⟩. The obstruction and ambiguity
-- are π₁₄(S¹⁰) and π₁₅(S¹⁰), respectively.
module Extension13 (f : S₊∙ 14 →∙ S₊∙ 13) (g : S₊∙ 13 →∙ S₊∙ 10)
  (zero₄ : isContr (Maps (S₊∙ 14) (S₊∙ 10)))
  (zero₅ : isContr (Maps (S₊∙ 15) (S₊∙ 10)))
  (e : GroupEquiv (ℤGroup/ 24) (π'Gr 12 (S₊∙ 10)))
  (marked : fst (fst e) (1 , tt) ≡ ∣ g ∣₂) where
  private
    Y = S₊∙ 10
    module A = Spheres (S₊∙ 9)
    module V = Extension f Y
      (λ p → Iso.inv propTruncTrunc1Iso (fst (isConnectedSubtr 1 8
        (isConnectedPath 9 (isConnectedPathSⁿ 9 (pt Y) (pt Y)) p refl))))
      zero₄
      (isOfHLevelRespectEquiv 0 (fst (A.sphere 13)) zero₅)

  restriction : Maps (cofib∙ (fst f)) Y ≃ Maps (S₊∙ 13) Y
  restriction = V.equivalence

  extension : Maps (cofib∙ (fst f)) Y
  extension = invEq restriction ∣ g ∣₂

  extends-ν : fst restriction extension ≡ ∣ g ∣₂
  extends-ν = secEq restriction ∣ g ∣₂

  unique : (x : Maps (cofib∙ (fst f)) Y) → fst restriction x ≡ ∣ g ∣₂ → x ≡ extension
  unique x p = sym (retEq restriction x) ∙ cong (invEq restriction) p

  classifies : (p : g ∘∙ f ≡ const∙ _ _) → ∣ V.C.specified-extension g p ∣₂ ≡ extension
  classifies p = unique _ (cong ∣_∣₂ (V.C.specified-extension-codomain g p))

  coordinates : fst (ℤGroup/ 24) ≃ Maps (cofib∙ (fst f)) Y
  coordinates = compEquiv (fst e) (invEquiv restriction)

  at-one : fst coordinates (1 , tt) ≡ extension
  at-one = cong (invEq restriction) marked

open import StableStems.ClassicalLow using (first; first-at-one)
open import StableSecond using (second-stem; second-stem-at-one)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import LowProducts using (η; η²; ν; η·η; η²·η)

private
  abstract
    comparison : cofib∙ (fst (η 2)) ≃∙ X
    comparison = compEquiv∙ (step (η 1)) (raise (compEquiv∙ (step (η 0)) (raise (step HopfMap))))

module Cohomotopy = Marked (η 2) (η² 1) (ν 0)
  (first 2) (second-stem 1) (third-stem 0)
  (first-at-one 2) (second-stem-at-one 1) (third-stem-at-one 0)
  (η·η 1) (η²·η 0) comparison

open Cohomotopy public using (collapse; cohomotopy; classes; chart; image-of-one)

module TodaCone = Extension13 (η 10) (ν 5) (fourth-stem 4) (fifth-stem 3)
  (third-stem 5) (third-stem-at-one 5)
