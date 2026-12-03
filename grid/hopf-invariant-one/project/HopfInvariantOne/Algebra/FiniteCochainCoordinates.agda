{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteCochainCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Comparison.Homology as HC

module Arrow {G H I M : AbGroup ℓ-zero} (d : AbGroupHom G H)
  (ig : AbGroupEquiv G I) (mh : AbGroupEquiv H M) (f : I .fst → M .fst)
  (reads : ∀ x → mh .fst .fst (d .fst x) ≡ f (ig .fst .fst x)) where
  private
    hom : AbGroupHom I M
    hom = compGroupHom (compGroupHom (GroupEquiv→GroupHom (invGroupEquiv ig)) d) (GroupEquiv→GroupHom mh)
    eq : ∀ x → hom .fst x ≡ f x
    eq x = reads (invEq (ig .fst) x) ∙ cong f (secEq (ig .fst) x)
  map : AbGroupHom I M
  map .fst = f
  map .snd = makeIsGroupHom (λ a b → sym (eq _) ∙ IsGroupHom.pres· (hom .snd) a b
    ∙ cong₂ (AbGroupStr._+_ (M .snd)) (eq a) (eq b))

module At (C : HC.ShortComplex ℓ-zero) (I M O : AbGroup ℓ-zero)
  (ix : AbGroupEquiv (HC.ShortComplex.Incoming C) I) (mx : AbGroupEquiv (HC.ShortComplex.Middle C) M)
  (ox : AbGroupEquiv (HC.ShortComplex.Outgoing C) O) (f : I .fst → M .fst) (g : M .fst → O .fst)
  (in-square : ∀ x → mx .fst .fst (HC.ShortComplex.incoming C .fst x) ≡ f (ix .fst .fst x))
  (out-square : ∀ x → ox .fst .fst (HC.ShortComplex.outgoing C .fst x) ≡ g (mx .fst .fst x)) where
  module S = HC.ShortComplex C
  module F = Arrow {G = S.Incoming} {H = S.Middle} {I = I} {M = M} S.incoming ix mx f in-square
  module G = Arrow {G = S.Middle} {H = S.Outgoing} {I = M} {M = O} S.outgoing mx ox g out-square
  complex : HC.ShortComplex ℓ-zero
  complex .HC.ShortComplex.Incoming = I
  complex .HC.ShortComplex.Middle = M
  complex .HC.ShortComplex.Outgoing = O
  complex .HC.ShortComplex.incoming = F.map
  complex .HC.ShortComplex.outgoing = G.map
  complex .HC.ShortComplex.square-zero x = sym (cong (λ a → g (f a)) (secEq (ix .fst) x))
    ∙ cong g (sym (in-square z)) ∙ sym (out-square (S.incoming .fst z)) ∙ cong (ox .fst .fst) (S.square-zero z)
    ∙ IsGroupHom.pres1 (ox .snd)
    where z = invEq (ix .fst) x
  chain : HC.ChainMap C complex
  chain .HC.ChainMap.onIncoming = GroupEquiv→GroupHom ix
  chain .HC.ChainMap.onMiddle = GroupEquiv→GroupHom mx
  chain .HC.ChainMap.onOutgoing = GroupEquiv→GroupHom ox
  chain .HC.ChainMap.incoming-square = in-square
  chain .HC.ChainMap.outgoing-square = out-square

  module Before = HC.Construction C
  module After = HC.Construction complex
  module Map = HC.Induced {source = C} {target = complex} chain

  abstract
    equivalence : AbGroupEquiv Before.Homology After.Homology
    equivalence = Map.homology-equivalence-from-middle-equiv (mx .fst .snd) (isEquiv→isSurjection (ix .fst .snd))
      (isMono→isInjective (GroupEquiv→GroupHom ox) (λ {x} {y} p → sym (retEq (ox .fst) x) ∙ cong (invEq (ox .fst)) p ∙ retEq (ox .fst) y))
    on-class : ∀ z → equivalence .fst .fst (Before.class z) ≡ After.class (Map.onCycles z)
    on-class z = refl
