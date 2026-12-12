{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Canonical.Boundary.CanonicalEvaluation4 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedAssociativity using (strictPrecomposeAsComposition)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Carriers.Canonical.Explicit.CanonicalEvaluation4 as Original
import Hopf.Carriers.Canonical.ConeExtensions.MapValue4 as Values

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module B = Original.Construction Cell proper inclusive weaken rank ident T propT inside X
  open B public using (module S; module P; module E; Selection; drop; all; forget)
  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module Q = B.Solid solid
    open Q public using (module C; Input; inputProp; mapInput; restrictInput; canonical; native;
      comparison; nativeSource; comparisonSource; reader; restriction)
    module M = Values.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid
    module Fixed (U : S.Region) where
      Inc : S.Region → Type ℓ
      Inc V = (q : Cell) → U q → V q
      Packet : S.Region → Type ℓ
      Packet V = Σ (P.TotalProgram4 U V) λ d → Σ (Inc V) λ inc →
        Σ (Selection U) λ fs → Input U V d inc fs
      apply : {V W : S.Region} (j : (q : Cell) → V q → W q) → Packet V → Packet W
      apply {V} {W} j (d , inc , fs , w) = P.mapTotal4 {U = U} {V = V} {W = W} j d ,
        (λ q h → j q (inc q h)) , fs , mapInput {U = U} {V = V} {W = W} j d inc fs w
      fusion : {V W : S.Region} (j : (q : Cell) → V q → W q) (d : Packet V) →
        Id.Identity {A = Packet all} (apply {V = V} {W = all} (forget V) d)
          (apply {V = W} {W = all} (forget W) (apply {V = V} {W = W} j d))
      fusion j d = Id.identity
      evaluate : Packet all → I → X → I → S.Cochain4 U X
      evaluate (d , inc , fs , w) i x h = snd (Q.readback U all d inc fs w i) x h
    module Run (U V : S.Region) (pair : P.TotalProgram4 U V)
      (inc : (q : Cell) → U q → V q) (fs : Selection U) (w : Input U V pair inc fs) where
      module F = Fixed U
      packet : F.Packet V
      packet = pair , inc , fs , w
      terminal = F.apply {V = V} {W = all} (forget V) packet
      original = Q.readback U V pair inc fs w
      terminalRead = Q.readback U all (fst terminal) (fst (snd terminal))
        (fst (snd (snd terminal))) (snd (snd (snd terminal)))
      sameValue : (i : I) (x : X) → Id.Identity {A = S.Cochain4 U X}
        (fst (original i) (S.const9 V x)) (fst (terminalRead i) (S.const9 all x))
      sameValue i x = M.mapValue {U = U} {V = V} {W = all} (forget V) pair inc fs w i (S.const9 all x)
      normal : (i : I) (x : X) → S.const4 U x ≡ fst (original i) (S.const9 V x)
      normal i x = Id.castPath {A = S.Cochain4 U X} Id.identity (Id.reverse (sameValue i x))
        (snd (terminalRead i) x)
      result : reader U V pair fs ≡ restriction U V inc
      result i = fst (original i) , normal i
    open Run public using () renaming (result to readback)
    readerComparison : (m : C.Model4) (U V : S.Region) (pair : P.TotalProgram4 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (witness : Input U V pair inclusion faces) →
      composeNormalized (S.const9 V {X = X}) (E.constEnv4 U) (S.const4 U {X = X})
        (E.makePair4 U V pair) (C.readEnvPair4 m U) ≡ restriction U V inclusion
    readerComparison m U V pair inclusion faces witness =
      sym (strictPrecomposeAsComposition (S.const9 V {X = X}) (E.makeEnv4 U V pair)
        (S.const4 U {X = X}) (C.readEnvPair4 m U))
      ∙ cong (strictPrecomposeNormalized (S.const9 V {X = X}) (E.makeEnv4 U V pair)
          (S.const4 U {X = X})) (comparison m U faces)
      ∙ readback U V pair inclusion faces witness
