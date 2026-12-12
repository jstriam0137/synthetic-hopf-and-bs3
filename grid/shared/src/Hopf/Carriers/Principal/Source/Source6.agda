{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Principal.Source.Source6 where

-- Required whole-path naturalities for the stage5 retained successor.
-- Their fresh-interval Identity cache prevents repeated expansion of the
-- entire normalized path in the next homotopy endpoint conversion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Carriers.Canonical.Tower.CanonicalEvaluation6 as Core

import Hopf.Carriers.Principal.Source.PreviousSource6 as Previous
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityComposition as IC
import Hopf.Foundations.InductiveIdentityRight as Right

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module B = Core.Construction Cell proper inclusive weaken rank ident T propT inside X
    using (module S; module P; Selection; all; forget; module Solid)
  module S = B.S
  module P = B.P
  Selection = B.Selection
  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    open B.Solid solid using (Input; mapInput; restrictInput; readback)

    module R = B.Solid solid
    module E = Previous.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid
    module At (U V W : S.Region) (j : (q : Cell) → U q → V q)
      (pair : P.TotalProgram6 V W) (inc : (q : Cell) → V q → W q) (fs : Selection V)
      (w : Input V W pair inc fs) where
      module Fu = R.Fixed U
      module Fv = R.Fixed V
      restrict : {Z : S.Region} → Fv.Packet Z → Fu.Packet Z
      restrict {Z} (d , c , f , t) = P.restrictTotal6 {U = U} {V = V} {W = Z} j d ,
        (λ q u → c q (j q u)) , (λ q u → f q (j q u)) , restrictInput {U = U} {V = V} {W = Z} j d c f t
      packet : Fv.Packet W
      packet = pair , inc , fs , w
      fromSource = Fv.apply {V = W} {W = B.all} (B.forget W) packet
      fromRestricted = Fu.apply {V = W} {W = B.all} (B.forget W) (restrict packet)
      fusion : Id.Identity {A = Fu.Packet B.all} (restrict fromSource) fromRestricted
      fusion = Id.identity
      before = readback V W pair inc fs w
      after = readback U W (fst (restrict packet)) (fst (snd (restrict packet)))
        (fst (snd (snd (restrict packet)))) (snd (snd (snd (restrict packet))))
      value : (i : I) (s : S.Cochain9 W X) → Id.Identity {A = S.Cochain6 U X}
        (S.res6 {U = U} {V = V} j {X = X} (fst (before i) s)) (fst (after i) s)
      value i s = Id.apply (λ d → fst (d i) s)
        (Id.reverse (E.sourceIdentity {U = U} {V = V} {W = W} j pair inc fs w))
      unit : (i : I) (x : X) (h : I) → Id.Identity {A = S.Cochain6 U X}
        (S.res6 {U = U} {V = V} j {X = X} (snd (before i) x h)) (snd (after i) x h)
      unit i x h = IC.compose
        (Id.apply (λ d → snd (d i) x h)
          (Id.reverse (E.sourceIdentity {U = U} {V = V} {W = B.all} j (fst fromSource)
            (fst (snd fromSource)) (fst (snd (snd fromSource))) (snd (snd (snd fromSource))))))
        (Id.apply (λ d → Fu.evaluate d i x h) fusion)

    sourceReadback : {U V W : S.Region} (j : (p : Cell) → U p → V p)
      (pair : P.TotalProgram6 V W) (inclusion : (p : Cell) → V p → W p) (faces : Selection V)
      (witness : Input V W pair inclusion faces) →
      cong (postcomposeNormalized (S.const9 W {X = X}) (S.const6 V {X = X})
        (S.res6 j {X = X})) (readback V W pair inclusion faces witness)
      ≡ readback U W (P.restrictTotal6 {U = U} {V = V} {W = W} j pair) (λ p u → inclusion p (j p u))
          (λ p u → faces p (j p u)) (restrictInput {U = U} {V = V} {W = W} j pair inclusion faces witness)
    sourceReadback {U = U} {V = V} {W = W} j pair inclusion faces witness a i =
      (λ s → Right.rightPath (At.value U V W j pair inclusion faces witness i s) a) ,
      (λ x h → Right.rightPath (At.unit U V W j pair inclusion faces witness i x h) a)

