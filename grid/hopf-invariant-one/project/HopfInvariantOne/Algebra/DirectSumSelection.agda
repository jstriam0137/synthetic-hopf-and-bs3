{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.DirectSumSelection where

-- Selecting a decidable subset of the basis of an actual direct sum
-- gives a split subgroup. The projection, kernel, retraction, inclusion
-- under enlargement and generatorwise mapping criterion are constructed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool.Base using (Bool; true; false; not; _and_)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties
open import Cubical.Algebra.AbGroup.Instances.DirectSumHIT
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP

module Construction {ℓ ℓ′} (Idx : Type ℓ) (G : Idx → AbGroup ℓ′) where
  Carrier : Idx → Type ℓ′
  Carrier k = G k .fst
  structure : (k : Idx) → AbGroupStr (Carrier k)
  structure k = G k .snd

  Total : AbGroup (ℓ-max ℓ ℓ′)
  Total = ⊕HIT-AbGr Idx Carrier structure
  open AbGroupStr (Total .snd)

  basis : (k : Idx) → AbGroupHom (G k) Total
  basis k = DS.base k , makeIsGroupHom (λ x y → sym (DS.base-add k x y))

  hom-agreement : ∀ {ℓ″} (H : AbGroup ℓ″) (f g : AbGroupHom Total H)
    → ((k : Idx) (a : Carrier k) → f .fst (DS.base k a) ≡ g .fst (DS.base k a))
    → (x : Total .fst) → f .fst x ≡ g .fst x
  hom-agreement H f g on-basis = DS.DS-Ind-Prop.f Idx Carrier structure _
    (λ _ → AbGroupStr.is-set (H .snd) _ _)
    (IsGroupHom.pres1 (f .snd) ∙ sym (IsGroupHom.pres1 (g .snd))) on-basis
    (λ {x} {y} px py → IsGroupHom.pres· (f .snd) x y
      ∙ cong₂ (AbGroupStr._+_ (H .snd)) px py
      ∙ sym (IsGroupHom.pres· (g .snd) x y))

  bilinear-vanishes : ∀ {ℓ″} (H : AbGroup ℓ″)
    (f : Total .fst → Total .fst → H .fst)
    (left-additive : (x y z : Total .fst)
      → f (x + y) z ≡ AbGroupStr._+_ (H .snd) (f x z) (f y z))
    (right-additive : (x y z : Total .fst)
      → f x (y + z) ≡ AbGroupStr._+_ (H .snd) (f x y) (f x z))
    → ((k l : Idx) (a : Carrier k) (b : Carrier l)
        → f (DS.base k a) (DS.base l b) ≡ AbGroupStr.0g (H .snd))
    → (x y : Total .fst) → f x y ≡ AbGroupStr.0g (H .snd)
  bilinear-vanishes H f left-additive right-additive on-basis =
    DS.DS-Ind-Prop.f Idx Carrier structure _
      (λ _ → isPropΠ λ _ → AbGroupStr.is-set (H .snd) _ _)
      (λ y → IsGroupHom.pres1 (leftHom y .snd))
      (λ k a → hom-agreement H
        (f (DS.base k a) , makeIsGroupHom (right-additive (DS.base k a))) trivGroupHom
        (λ l b → on-basis k l a b))
      (λ {x} {y} px py z → left-additive x y z
        ∙ cong₂ (AbGroupStr._+_ (H .snd)) (px z) (py z)
        ∙ AbGroupStr.+IdR (H .snd) (AbGroupStr.0g (H .snd)))
    where
    leftHom : (y : Total .fst) → AbGroupHom Total H
    leftHom y = (λ x → f x y) , makeIsGroupHom (λ x z → left-additive x z y)

  conditional : Bool → AbGroupHom Total Total
  conditional true = idGroupHom
  conditional false = trivGroupHom

  map-conditional : (f : AbGroupHom Total Total) (b : Bool) (x : Total .fst)
    → f .fst (conditional b .fst x) ≡ conditional b .fst (f .fst x)
  map-conditional f true x = refl
  map-conditional f false x = IsGroupHom.pres1 (f .snd)

  conditional-compose : (b c : Bool) (x : Total .fst)
    → conditional c .fst (conditional b .fst x) ≡ conditional (b and c) .fst x
  conditional-compose true true x = refl
  conditional-compose true false x = refl
  conditional-compose false true x = refl
  conditional-compose false false x = refl

  select : (Idx → Bool) → AbGroupHom Total Total
  select keep = UP.⊕HIT→H-hom Idx Carrier structure Total
    (λ k → compGroupHom (basis k) (conditional (keep k)))

  select-basis : (keep : Idx → Bool) (k : Idx) (a : Carrier k)
    → select keep .fst (DS.base k a) ≡ conditional (keep k) .fst (DS.base k a)
  select-basis keep k a = refl

  select-included : (keep : Idx → Bool) (k : Idx) (a : Carrier k)
    → keep k ≡ true → select keep .fst (DS.base k a) ≡ DS.base k a
  select-included keep k a p = cong (λ b → conditional b .fst (DS.base k a)) p

  select-excluded : (keep : Idx → Bool) (k : Idx) (a : Carrier k)
    → keep k ≡ false → select keep .fst (DS.base k a) ≡ 0g
  select-excluded keep k a p = cong (λ b → conditional b .fst (DS.base k a)) p

  select-cong : (keep other : Idx → Bool) → ((k : Idx) → keep k ≡ other k)
    → (x : Total .fst) → select keep .fst x ≡ select other .fst x
  select-cong keep other equal = hom-agreement Total (select keep) (select other)
    (λ k a → cong (λ b → conditional b .fst (DS.base k a)) (equal k))

  select-compose : (keep other : Idx → Bool) (x : Total .fst)
    → select keep .fst (select other .fst x) ≡ select (λ k → keep k and other k) .fst x
  select-compose keep other = hom-agreement Total
    (compGroupHom (select other) (select keep)) (select (λ k → keep k and other k)) on-basis
    where
    on-basis : (k : Idx) (a : Carrier k)
      → select keep .fst (select other .fst (DS.base k a))
        ≡ select (λ j → keep j and other j) .fst (DS.base k a)
    on-basis k a = map-conditional (select keep) (other k) (DS.base k a)
      ∙ conditional-compose (keep k) (other k) (DS.base k a)

  select-none : (x : Total .fst) → select (λ _ → false) .fst x ≡ 0g
  select-none = hom-agreement Total (select (λ _ → false)) trivGroupHom (λ _ _ → refl)

  select-all : (x : Total .fst) → select (λ _ → true) .fst x ≡ x
  select-all = hom-agreement Total (select (λ _ → true)) idGroupHom (λ _ _ → refl)

  select-idempotent : (keep : Idx → Bool) (x : Total .fst)
    → select keep .fst (select keep .fst x) ≡ select keep .fst x
  select-idempotent keep x = select-compose keep keep x
    ∙ select-cong (λ k → keep k and keep k) keep (λ k → same (keep k)) x
    where
    same : (b : Bool) → b and b ≡ b
    same false = refl
    same true = refl

  complement-annihilates : (keep : Idx → Bool) (x : Total .fst)
    → select (λ k → not (keep k)) .fst (select keep .fst x) ≡ 0g
  complement-annihilates keep x = select-compose (λ k → not (keep k)) keep x
    ∙ select-cong (λ k → not (keep k) and keep k) (λ _ → false) (λ k → disjoint (keep k)) x
    ∙ select-none x
    where
    disjoint : (b : Bool) → not b and b ≡ false
    disjoint false = refl
    disjoint true = refl

  cover : (keep : Idx → Bool) (x : Total .fst)
    → select keep .fst x + select (λ k → not (keep k)) .fst x ≡ x
  cover keep = hom-agreement Total
    (addGroupHom Total Total (select keep) (select (λ k → not (keep k)))) idGroupHom on-basis
    where
    on-basis : (k : Idx) (a : Carrier k)
      → select keep .fst (DS.base k a) + select (λ j → not (keep j)) .fst (DS.base k a)
        ≡ DS.base k a
    on-basis k a = conditional-cover (keep k) (DS.base k a)
      where
      conditional-cover : (b : Bool) (x : Total .fst)
        → conditional b .fst x + conditional (not b) .fst x ≡ x
      conditional-cover true x = +IdR x
      conditional-cover false x = +IdL x

  module Subset (keep : Idx → Bool) where
    discard = select (λ k → not (keep k))

    Group : AbGroup (ℓ-max ℓ ℓ′)
    Group = Group→AbGroup (kerGroup discard)
      (λ x y → kerGroup≡ discard (+Comm (x .fst) (y .fst)))

    inclusion : AbGroupHom Group Total
    inclusion = fst , makeIsGroupHom (λ _ _ → refl)

    project : AbGroupHom Total Group
    project .fst x = select keep .fst x , complement-annihilates keep x
    project .snd = makeIsGroupHom λ x y → kerGroup≡ discard (IsGroupHom.pres· (select keep .snd) x y)

    fixed : (x : Group .fst) → select keep .fst (x .fst) ≡ x .fst
    fixed x = sym (+IdR (select keep .fst (x .fst)))
      ∙ cong (select keep .fst (x .fst) +_) (sym (x .snd)) ∙ cover keep (x .fst)

    retract : (x : Group .fst) → project .fst (inclusion .fst x) ≡ x
    retract x = kerGroup≡ discard (fixed x)

  -- A mapping criterion checked on actual basis elements extends to the
  -- selected subgroup, even when the map itself changes the basis.
  module Mapping (keep other : Idx → Bool) (f : AbGroupHom Total Total)
    (basis-respects : (k : Idx) (a : Carrier k) → keep k ≡ true
      → select (λ j → not (other j)) .fst (f .fst (DS.base k a)) ≡ 0g) where
    module Source = Subset keep
    module Target = Subset other

    private
      projected-zero : (x : Total .fst)
        → Target.discard .fst (f .fst (select keep .fst x)) ≡ 0g
      projected-zero = hom-agreement Total
        (compGroupHom (compGroupHom (select keep) f) Target.discard) trivGroupHom on-basis
        where
        on-basis : (k : Idx) (a : Carrier k)
          → Target.discard .fst (f .fst (select keep .fst (DS.base k a))) ≡ 0g
        on-basis k a = cases (keep k) refl
          where
          cases : (b : Bool) → keep k ≡ b
            → Target.discard .fst (f .fst (select keep .fst (DS.base k a))) ≡ 0g
          cases true selected = cong (λ z → Target.discard .fst (f .fst z)) (select-included keep k a selected)
            ∙ basis-respects k a selected
          cases false selected = cong (λ z → Target.discard .fst (f .fst z)) (select-excluded keep k a selected)
            ∙ cong (Target.discard .fst) (IsGroupHom.pres1 (f .snd))
            ∙ IsGroupHom.pres1 (Target.discard .snd)

    restrict : AbGroupHom Source.Group Target.Group
    restrict .fst x = f .fst (x .fst) ,
      (cong (λ z → Target.discard .fst (f .fst z)) (sym (Source.fixed x)) ∙ projected-zero (x .fst))
    restrict .snd = makeIsGroupHom λ x y → kerGroup≡ Target.discard
      (IsGroupHom.pres· (f .snd) (x .fst) (y .fst))
