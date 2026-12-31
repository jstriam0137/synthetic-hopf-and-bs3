{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FreeBinaryFamily where

-- Generation and the extension property for an indexed binary basis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (invGroupEquiv; GroupEquiv→GroupHom; compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.CommRing using (CommRing→AbGroup)
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.DirectSumSelection as Basis
open import BinaryFrames using (Two)
open IsGroupHom

module At (I : Type) (V : AbGroup ℓ-zero) (v : I → fst V) where
  private module G = AbGroupStr (snd V)
  Generate : Type₁
  Generate = (Q : fst V → Type) → ((x : fst V) → isProp (Q x)) → Q G.0g →
    ((x y : fst V) → Q x → Q y → Q (x G.+ y)) → ((i : I) → Q (v i)) → (x : fst V) → Q x

  Extend : Type₁
  Extend = (W : AbGroup ℓ-zero) → Two W → (f : I → fst W) →
    Σ[ g ∈ AbGroupHom V W ] ((t : I) → fst g (v t) ≡ f t)

  Free = Generate × Extend

B = CommRing→AbGroup BoolCR
module Base (I : Type) = Basis.Construction I (λ _ → B)

private
  module Scalar (W : AbGroup ℓ-zero) (two : Two W) (x : fst W) where
    module G = AbGroupStr (snd W)
    value : Bool → fst W
    value false = G.0g
    value true = x
    product : (a b : Bool) → value (AbGroupStr._+_ (snd B) a b) ≡ value a G.+ value b
    product false false = sym (G.+IdL _)
    product false true = sym (G.+IdL _)
    product true false = sym (G.+IdR _)
    product true true = sym (two x)
    maps : AbGroupHom B W
    maps = value , makeIsGroupHom product

module Chart (I : Type) (V : AbGroup ℓ-zero) (v : I → fst V)
  (e : AbGroupEquiv (Base.Total I) V)
  (on : (i : I) → fst (fst e) (fst (Base.basis I i) true) ≡ v i) where
  private
    module M = Base I using (Carrier; Total; basis; structure)
    module G = AbGroupStr (snd V)
    module F = At I V v using (Extend; Generate)

  generate : F.Generate
  generate Q prop z plus q y = subst Q (secEq (fst e) y)
    (DS.DS-Ind-Prop.f I M.Carrier M.structure
      (λ x → Q (fst (fst e) x)) (λ x → prop _) neutral basis
      (λ {x} {y} p r → subst Q (sym (pres· (snd e) x y)) (plus _ _ p r))
      (invEq (fst e) y))
    where
    neutral = subst Q (sym (pres1 (snd e))) z
    basis : (i : I) (a : Bool) → Q (fst (fst e) (fst (M.basis i) a))
    basis i false = subst Q (cong (fst (fst e)) (sym (pres1 (snd (M.basis i))))) neutral
    basis i true = subst Q (sym (on i)) (q i)

  extend : F.Extend
  extend W two f = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) total , λ i →
    cong (fst total) (cong (invEq (fst e)) (sym (on i)) ∙ retEq (fst e) _)
    where
    total : AbGroupHom M.Total W
    total = UP.⊕HIT→H-hom I M.Carrier M.structure W (λ i → Scalar.maps W two (f i))
