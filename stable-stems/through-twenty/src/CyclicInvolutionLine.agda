{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CyclicInvolutionLine where

-- The two-torsion of a cyclic group of order 2m.  Its marked
-- involution is m times the specified generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Sum as Sum using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.TwoValues using (module Pair)
open IsGroupHom

module At {G : Group₀} (c : Comm G) (n m : ℕ)
    (e : GroupEquiv (ℤGroup/ suc n) G) (s : 2 · m ≡ suc n) where
  module A = GroupStr (snd G)
  module C = Chart n G e
  module L = Torsion G c 2
  module V = GroupStr (snd L.group)
  involution = pos m ℤ[ G ]· C.generator

  abstract
    two : isInKer L.scale involution
    two = sym (multiply G C.generator 2 m)
      ∙ cong (λ j → pos j ℤ[ G ]· C.generator) s ∙ C.period _

  marked : fst L.group
  marked = involution , two

  private
    module D = Pair G involution two
    scale = Torsion.scale G c m
    line : GroupHom (ℤGroup/ 2) L.group
    line = Generated.hom L.group marked 1 (kerGroup≡ L.scale two)

  abstract
    cases : (x : fst L.group) → (x ≡ V.1g) ⊎ (x ≡ marked)
    cases (x , p) =
      let v , q = C.divide 1 m s x p
          k = fst (invEq (fst e) v)
          t = sym (homPresℤ· scale C.generator (pos k)) ∙ cong (fst scale) (C.generates v) ∙ q
      in Sum.map (kerGroup≡ L.scale) (kerGroup≡ L.scale) (subst D.Either t (D.times k))

    value : fst line fone ≡ marked
    value = V.·IdR marked

    onto : isSurjective line
    onto x = Sum.rec (λ z → T.∣ fzero , pres1 (snd line) ∙ sym z ∣₁)
      (λ z → T.∣ fone , value ∙ sym z ∣₁) (cases x)

    mono : ¬ (involution ≡ A.1g) → isInjective line
    mono nz = ℤ/2-elim {A = λ j → isInKer line j → j ≡ fzero}
      (λ _ → refl) (λ p → Empty.rec (nz (cong fst (sym value ∙ p))))

  chart : ¬ (involution ≡ A.1g) → GroupEquiv (ℤGroup/ 2) L.group
  chart nz = BijectionIsoToGroupEquiv (bijIso line (mono nz) onto)
