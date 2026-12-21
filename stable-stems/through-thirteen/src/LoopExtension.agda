{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopExtension where

-- A degree-twenty integral class on ΩS¹¹ extends across both
-- suspension units. The first possible obstruction is evaluation
-- on the adjoint of the odd Whitehead square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (fiber; equivToIso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPath')
open import Cubical.Data.Nat using (ℕ; suc; +-comm; snotz)
open import Cubical.Data.Int using (pos; abs; ·lCancel)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^→; Ω→∘∙)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'Gr≅πGr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ⁻)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupIso→GroupEquiv; GroupEquiv→GroupHom; compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (loop-fiber-equivalence; loop-fiber-projection)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Coeff
open import SevenFibreHopf using (module Adj)
import StemSeven.RimRunSquare as Rim
import SquareOrder
import FiberGap

-- Unlike a vanishing statement for all classes on the fibre, this
-- hypothesis concerns just the restriction of the given class.
module Descent {A B Z : Type₀} (r : ℕ) (f : A → B)
    (conn : isConnectedFun r f) (b₀ : B) (base : isConnected 2 B)
    (level : isOfHLevel (suc r) Z) (u : A → Z) where
  private
    Fill : B → Type₀
    Fill b = fiber (λ (w : Unit → Z) (_ : fiber f b) → w tt) (u ∘ fst)
    unique : (b : B) → isProp (Fill b)
    unique b = isOfHLevelPrecomposeConnected 1 r (λ _ → Z , level)
      (λ _ → tt) (isConnected→isConnectedFun _ (conn b)) (u ∘ fst)

  abstract
    descend : T.∥ Σ[ z ∈ Z ] ((x : fiber f b₀) → u (fst x) ≡ z) ∥₁ →
      Σ[ v ∈ (B → Z) ] v ∘ f ≡ u
    descend h = (λ b → fst (s b) tt) , funExt λ a → funExt⁻ (snd (s (f a))) (a , refl)
      where
      t : Fill b₀
      t = T.rec (unique b₀) (λ { (z , p) → (λ _ → z) , funExt λ x → sym (p x) }) h
      s : (b : B) → Fill b
      s = Iso.inv (elim.isIsoPrecompose (λ (_ : Unit) → b₀) 1
        (λ b → Fill b , unique b) (isConnectedPoint 1 base b₀)) (λ _ → t)

Source = Ω (S₊∙ 11)
Target = Ω (Ω (Ω (S₊∙ 13)))
inclusion : Source →∙ Target
inclusion = Ω^→ 2 (toSuspPointed (S₊∙ 12)) ∘∙ Ω→ (toSuspPointed (S₊∙ 11))

module R = Rim.At 9
adjoint : S₊∙ 20 →∙ Source
adjoint = Ω→ R.W.w ∘∙ toSuspPointed (S₊∙ 20)

module Geometry where
  module B = R.M
  module Read = B.J₂.LoopComparison 11 (sphereConnected 11)
    (isConnectedSubtr 2 10 (subst (λ k → isConnected k (S₊ 11))
      (+-comm 2 10) (sphereConnected 11)))
  f = Ω→ B.bottom
  g = Ω^→ 2 (toSuspPointed (S₊∙ 12)) ∘∙ Ω→ B.read
  F = fiber∙ f
  projection : F →∙ Source
  projection = fst , refl
  e = loop-fiber-equivalence 1 B.bottom
  cover : S₊∙ 20 →∙ F
  cover = ≃∙map e ∘∙ (Ω→ B.rim ∘∙ toSuspPointed (S₊∙ 20))

  abstract
    connected : isConnectedFun 21 (fst f)
    connected = isConnectedΩ^→ 21 1 B.bottom
      (inrConnected 22 (λ _ → tt) (fold⋁ ∘ B.J₂.W)
        (isConnected→isConnectedFun 22 (isConnectedRetractFromIso 22
          (IsoSphereJoin 10 10) (sphereConnected 21))))

    base-high : isConnected 4 (typ (Ω B.stage))
    base-high = isConnectedFun→isConnected 4 (isConnectedFunCancel (fst f) (λ _ → tt) 3
      (isConnectedFunSubtr 3 18 _ connected)
      (isConnected→isConnectedFun 4 (isConnectedSubtr 4 7 (isConnectedPath 11 (sphereConnected 11) _ _))))

    base : isConnected 2 (typ (Ω B.stage))
    base = isConnectedSubtr 2 2 base-high

    high : isConnectedFun 22 (fst g)
    high = isConnectedComp _ _ 22
      (isConnectedΩ^→ 23 2 (toSuspPointed (S₊∙ 12)) (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12)))
      (isConnectedFunSubtr 22 10 _ (isConnectedΩ^→ 32 1 B.read B.read-connected))

    cover-connected : isConnectedFun 30 (fst cover)
    cover-connected = isConnectedComp _ _ 30 (isEquiv→isConnected _ (snd (fst e)) _)
      (isConnectedComp _ _ 30 (isConnectedΩ^→ 30 1 B.rim B.rim-connected)
        (isConnectedFunSubtr 30 10 _ (isConnectedσ 19 {A = S₊∙ 20} (sphereConnected 20))))

    onto : isConnectedFun 21 (fst cover)
    onto = isConnectedFunSubtr 21 9 _ cover-connected

    agree : B.read ∘∙ B.bottom ≡ toSuspPointed (S₊∙ 11)
    agree = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt Read.bottom-is-suspension-unit)

    triangle : (x : typ Source) → fst g (fst f x) ≡ fst inclusion x
    triangle x = cong (fst (Ω^→ 2 (toSuspPointed (S₊∙ 12)))) (cong (λ h → fst h x)
      (sym (Ω→∘∙ B.read B.bottom) ∙ cong Ω→ agree))

    proj : projection ∘∙ ≃∙map e ≡ Ω→ R.forget
    proj = loop-fiber-projection 1 B.bottom

    looped : Ω→ R.forget ∘∙ Ω→ B.rim ≡ Ω→ R.W.w
    looped = sym (Ω→∘∙ R.forget B.rim) ∙ cong Ω→ R.compare

    projects : (s : S₊ 20) → fst (fst cover s) ≡ fst adjoint s
    projects s = cong (λ h → fst h (fst (Ω→ B.rim) (fst (toSuspPointed (S₊∙ 20)) s)))
      proj ∙ cong (λ h → fst h (fst (toSuspPointed (S₊∙ 20)) s)) looped

open Geometry

private
  module Along {A B C S : Type₀} (f : A → B) (g : B → C) (h : A → C)
    (b : B) (c : isConnected 2 B) (cf : isConnectedFun 21 f) (cg : isConnectedFun 22 g)
    (e : (x : A) → g (f x) ≡ h x)
    (p : S → fiber f b) (cp : isConnectedFun 21 p)
    (t : S → A) (q : (s : S) → fst (p s) ≡ t s) where
    abstract
      run : {Z : Type₀} → isOfHLevel 22 Z → (u : A → Z) →
        T.∥ Σ[ z ∈ Z ] ((s : S) → u (t s) ≡ z) ∥₁ →
        Σ[ v ∈ (C → Z) ] v ∘ h ≡ u
      run {Z} level u null = v , funExt λ x →
        cong v (sym (e x)) ∙ funExt⁻ (Iso.sec i (fst d)) (f x) ∙ funExt⁻ (snd d) x
        where
        small : T.∥ Σ[ z ∈ Z ] ((x : fiber f b) → u (fst x) ≡ z) ∥₁
        small = T.map (λ { (z , a) → z , Iso.inv (elim.isIsoPrecompose p 21
          (λ x → (u (fst x) ≡ z) , isOfHLevelPath' 21 level _ _) cp)
          (λ s → cong u (q s) ∙ a s) }) null
        d : Σ[ w ∈ (B → Z) ] w ∘ f ≡ u
        d = Descent.descend 21 f cf b c level u small
        i : Iso (C → Z) (B → Z)
        i = elim.isIsoPrecompose g 22 (λ _ → Z , level) cg
        v : C → Z
        v = Iso.inv i (fst d)

abstract
  extend-over : {Z : Type₀} → isOfHLevel 22 Z → (u : typ Source → Z) →
    T.∥ Σ[ z ∈ Z ] ((s : S₊ 20) → u (fst adjoint s) ≡ z) ∥₁ →
    Σ[ v ∈ (typ Target → Z) ] v ∘ fst inclusion ≡ u
  extend-over = Along.run (fst f) (fst g) (fst inclusion) (pt (Ω B.stage)) base connected high
    triangle (fst cover) onto (fst adjoint) projects

module DegreeRestriction where
  open IsGroupHom
  K = EM∙ ℤAbGroup 20
  G = π'Gr 19 K
  module A = Adj (S₊∙ 10) 19
  module H = FiberGap.With ℤAbGroup

  abstract
    coefficients : (n : ℕ) → GroupEquiv (π'Gr (suc n) (EM∙ ℤAbGroup (suc (suc n)))) ℤGroup
    coefficients n = compGroupEquiv (GroupIso→GroupEquiv (π'Gr≅πGr (suc n) (EM∙ ℤAbGroup (suc (suc n)))))
      (Coeff.Coefficients.EM-homotopy-equivalence ℤAbGroup n)

  module Infinite {U : Cubical.Algebra.Group.Base.Group₀} (e : GroupEquiv U ℤGroup) where
    number = GroupEquiv→GroupHom e
    open Cubical.Algebra.Group.Base.GroupStr (snd U) using (1g)
    abstract
      cancel : (x : fst U) → pos 2 ℤ[ U ]· x ≡ 1g → x ≡ 1g
      cancel x p = isoFunInjective (equivToIso (fst e)) x _
        (·lCancel (pos 2) (fst number x) (fst number 1g)
          (ℤ·≡· (pos 2) (fst number x) ∙ sym (homPresℤ· number x (pos 2))
            ∙ cong (fst number) (p ∙ sym (rUnitℤ· U (pos 2)))
            ∙ homPresℤ· number 1g (pos 2)
            ∙ sym (ℤ·≡· (pos 2) (fst number 1g))) (λ q → snotz (cong abs q)))

  abstract
    transposed : (w : S₊∙ 21 →∙ S₊∙ 11) →
      ST.∣ Ω→ w ∘∙ toSuspPointed (S₊∙ 20) ∣₂ ≡ fst A.down ST.∣ w ∣₂
    transposed w = cong ST.∣_∣₂ (→∙Homogeneous≡
      {f∙ = Ω→ w ∘∙ toSuspPointed (S₊∙ 20)} {g∙ = botᵣ⁻ {A = S₊∙ 10} 20 w}
      (isHomogeneousPath _ _) refl)
    torsion : pos 2 ℤ[ π'Gr 19 Source ]· ST.∣ adjoint ∣₂ ≡ 1π' 20
    torsion = cong (pos 2 ℤ[ π'Gr 19 Source ]·_) (transposed R.W.w)
      ∙ sym (homPresℤ· A.down ST.∣ R.W.w ∣₂ (pos 2))
      ∙ cong (fst A.down) (SquareOrder.OddSquare.On.twice 8 50 refl)
      ∙ pres1 (snd A.down)

    zero : (u : Source →∙ K) → ST.∣ u ∘∙ adjoint ∣₂ ≡ 1π' 20
    zero u = Infinite.cancel (coefficients 18) _ (sym (homPresℤ· post ST.∣ adjoint ∣₂ (pos 2))
      ∙ cong (fst post) torsion ∙ pres1 (snd post))
      where
      post : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 19 Source) G
      post = π'∘∙Hom 19 u

    null : (u : typ Source → typ K) →
      T.∥ Σ[ z ∈ typ K ] ((s : S₊ 20) → u (fst adjoint s) ≡ z) ∥₁
    null u = T.rec T.squash₁ (λ p → T.map
      (λ q → pt K , funExt⁻ (cong fst q)) (Iso.fun ST.PathIdTrunc₀Iso (zero (u , p))))
      (H.paths 19 (u (pt Source)))

open DegreeRestriction

abstract
  extension : (u : typ Source → EM ℤAbGroup 20) →
    Σ[ v ∈ (typ Target → EM ℤAbGroup 20) ] v ∘ fst inclusion ≡ u
  extension u = extend-over (hLevelEM ℤAbGroup 20) u (null u)

  extend : (u : typ Source → EM ℤAbGroup 20) →
    T.∥ Σ[ v ∈ (typ Target → EM ℤAbGroup 20) ] v ∘ fst inclusion ≡ u ∥₁
  extend u = T.∣ extension u ∣₁
