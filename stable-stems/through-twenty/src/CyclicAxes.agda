{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicAxes where

-- Evaluate a homomorphism on a product of two finite cyclic groups.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (idGroupEquiv; compGroupHom; GroupEquiv→GroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.TwoValues using (module Cyclic)
open IsGroupHom

module With (m n : ℕ) {G : Group₀}
  (e : GroupEquiv (DirProd (ℤGroup/ (2 + m)) (ℤGroup/ (2 + n))) G) where
  private
    M = ℤGroup/ (2 + m)
    N = ℤGroup/ (2 + n)
    module X = GroupStr (snd M)
    module Y = GroupStr (snd N)
    module A = Cyclic m {M} idGroupEquiv (1 , tt) refl
    module B = Cyclic n {N} idGroupEquiv (1 , tt) refl
    coord = invEq (fst e)
  i j : fst G → ℕ
  i x = fst (fst (coord x))
  j x = fst (snd (coord x))

  left = fst (fst e) ((1 , tt) , Y.1g)
  right = fst (fst e) (X.1g , (1 , tt))

  module Map {H : Group₀} (f : GroupHom G H) where
    private
      module Z = GroupStr (snd H)
      k = compGroupHom (GroupEquiv→GroupHom e) f
      a : GroupHom M H
      a = compGroupHom ((λ u → u , Y.1g) , makeIsGroupHom (λ u v → λ t → u X.· v , sym (Y.·IdR Y.1g) t)) k
      b : GroupHom N H
      b = compGroupHom ((λ v → X.1g , v) , makeIsGroupHom (λ u v → λ t → sym (X.·IdR X.1g) t , u Y.· v)) k

    abstract
      evaluate : (x : fst G) → fst f x ≡
        (pos (i x) ℤ[ H ]· fst f left) Z.· (pos (j x) ℤ[ H ]· fst f right)
      evaluate x = cong (fst f) (sym (secEq (fst e) x))
        ∙ cong (fst k) (λ t → sym (X.·IdR u) t , sym (Y.·IdL v) t)
        ∙ pres· (snd k) (u , Y.1g) (X.1g , v)
        ∙ cong₂ Z._·_ (cong (fst a) (A.expand u) ∙ homPresℤ· a (1 , tt) (pos (i x)))
          (cong (fst b) (B.expand v) ∙ homPresℤ· b (1 , tt) (pos (j x)))
        where
        u : fst M
        u = fst (coord x)
        v : fst N
        v = snd (coord x)

      second : {y : fst H} → fst f left ≡ Z.1g → fst f right ≡ y → (x : fst G) →
        fst f x ≡ pos (j x) ℤ[ H ]· y
      second p q x = evaluate x
        ∙ cong₂ Z._·_ (cong (pos (i x) ℤ[ H ]·_) p ∙ rUnitℤ· H (pos (i x)))
          (cong (pos (j x) ℤ[ H ]·_) q) ∙ Z.·IdL _

  -- Lifts of the two axes give a section on underlying sets.
  -- No period condition on the lifts, hence no splitting, is assumed.
  module Lifts {H : Group₀} (p : GroupHom H G)
    (x y : fst H) (u : fst p x ≡ left) (v : fst p y ≡ right) where
    private
      module A₁ = GroupStr (snd H)
      module B₁ = GroupStr (snd G)
      module Coordinates = Map (GroupEquiv→GroupHom idGroupEquiv)

    choose : fst G → fst H
    choose z = (pos (i z) ℤ[ H ]· x) A₁.· (pos (j z) ℤ[ H ]· y)

    abstract
      section : (z : fst G) → fst p (choose z) ≡ z
      section z = pres· (snd p) (pos (i z) ℤ[ H ]· x) (pos (j z) ℤ[ H ]· y)
        ∙ cong₂ B₁._·_ (homPresℤ· p x (pos (i z)) ∙ cong (pos (i z) ℤ[ G ]·_) u)
          (homPresℤ· p y (pos (j z)) ∙ cong (pos (j z) ℤ[ G ]·_) v)
        ∙ sym (Coordinates.evaluate z)
