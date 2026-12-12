{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TensorNine where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; _·_; _+_; ·-comm; ·-suc; ·-assoc; inj-·sm)
open import Cubical.Data.Nat.Mod using (_mod_; mod-rUnitMul)
open import Cubical.Data.Int using (ℤ; pos; abs; abs·)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ; ℤ·≡·)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (rightDistr-⌣)
open import TensorSeven using (Bottom; p₁; p₂; p₃; c₂; c₂₂; c₂₃; triple)
open import TensorGenerator public using (H; coordinate; coordinate-one; expand)
open import StemSeven.TorsionTransfer using (module Torsion)

private
  S = S₊ 2
  χ = GroupEquiv→GroupHom coordinate

  abstract
    -- Cancel 3 in 6a = 9b. Then 4a is a multiple of 3, while
    -- 4a and a have the same remainder.
    cancel : (a b : ℕ) → a · 6 ≡ 9 · b → a mod 3 ≡ 0
    cancel a b p = mod-rUnitMul 3 a a
      ∙ cong (_mod 3) (cong (a +_) (·-comm 3 a) ∙ sym (·-suc a 3)
        ∙ ·-assoc a 2 2 ∙ cong (_· 2) twice ∙ sym (·-assoc 3 b 2))
      ∙ sym (mod-rUnitMul 3 0 (b · 2))
      where
      twice : a · 2 ≡ 3 · b
      twice = inj-·sm {l = a · 2} {m = 2} {n = 3 · b}
        (sym (·-assoc a 2 3) ∙ p ∙ sym (·-assoc 3 3 b) ∙ ·-comm 3 (3 · b))

    six : fst χ (pos 6 ℤ[ H ]· triple) ≡ pos 6
    six = homPresℤ· χ triple (pos 6)
      ∙ cong (pos 6 ℤ[ ℤGroup ]·_) coordinate-one ∙ rUnitℤ·ℤ (pos 6)

    read : (m : ℤ) (x : fst H) → abs (fst χ (m ℤ[ H ]· x)) ≡ abs m · abs (fst χ x)
    read m x = cong abs (homPresℤ· χ x m ∙ sym (ℤ·≡· m (fst χ x))) ∙ abs· m (fst χ x)

abstract
  obstruct : (m : ℤ) → ¬ (abs m mod 3 ≡ 0) → (v : fst H) →
    ¬ (m ℤ[ H ]· (pos 6 ℤ[ H ]· triple) ≡ pos 9 ℤ[ H ]· v)
  obstruct m unit v p = unit (cancel (abs m) (abs (fst χ v))
    (sym (read m (pos 6 ℤ[ H ]· triple) ∙ cong (λ z → abs m · abs z) six)
      ∙ cong (abs ∘ fst χ) p ∙ read (pos 9) v))

axis : (S → S) → Bottom → Bottom
axis d (x , y , z) = d x , y , z

private
  A = coHomGr 2 S
  right : (b : coHom 4 Bottom) → GroupHom (coHomGr 2 Bottom) H
  right b = (_⌣ b) , makeIsGroupHom (λ x y → rightDistr-⌣ 2 4 x y b)
  multiply : GroupHom A H
  multiply = compGroupHom (coHomMorph 2 p₁) (right (c₂₂ ⌣ c₂₃))
  scale : GroupHom H H
  scale = Torsion.scale H (commₕ 6) 9

  abstract
    natural : (d : S → S) (a b c : coHom 2 S) →
      coHomFun 6 (axis d) (coHomFun 2 p₁ a ⌣ (coHomFun 2 p₂ b ⌣ coHomFun 2 p₃ c))
      ≡ coHomFun 2 p₁ (coHomFun 2 d a) ⌣ (coHomFun 2 p₂ b ⌣ coHomFun 2 p₃ c)
    natural d = ST.elim3 (λ _ _ _ → ST.isSetPathImplicit) λ _ _ _ → refl

    marked : (d : S → S) → coHomFun 2 d c₂ ≡ pos 9 ℤ[ A ]· c₂ →
      coHomFun 6 (axis d) triple ≡ pos 9 ℤ[ H ]· triple
    marked d eq = natural d c₂ c₂ c₂ ∙ cong (fst multiply) eq ∙ homPresℤ· multiply c₂ (pos 9)

abstract
  divisible : (d : S → S) → coHomFun 2 d c₂ ≡ pos 9 ℤ[ A ]· c₂ →
    (v : fst H) → coHomFun 6 (axis d) v ≡ pos 9 ℤ[ H ]· v
  divisible d eq v = let m = fst χ v in
    cong (coHomFun 6 (axis d)) (expand v)
    ∙ homPresℤ· (coHomMorph 6 (axis d)) triple m
    ∙ cong (m ℤ[ H ]·_) (marked d eq) ∙ sym (homPresℤ· scale triple m)
    ∙ cong (fst scale) (sym (expand v))
