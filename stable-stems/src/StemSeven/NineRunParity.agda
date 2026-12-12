{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineRunParity where

-- Triples in the third stem are multiples of the tripled
-- quaternionic projection. In any image killed by two this gives
-- just two possibilities for the image of an arbitrary element.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import StemSeven.EtaPre using (module With)

G = π'Gr 7 (S₊∙ 5)
Map = S₊∙ 7 →∙ S₊∙ 4
a : Map → fst G
a q = pos 3 ℤ[ G ]· ST.∣ suspMap 6 q ∣₂
Triples : Map → Type₀
Triples q = (v : fst G) → T.∥ Σ[ i ∈ Fin 8 ]
  pos 3 ℤ[ G ]· v ≡ pos (fst i) ℤ[ G ]· a q ∥₁

module On (q : Map) (covers : Triples q) (H : Group₀) (f : GroupHom G H)
  (two : (x : fst G) → pos 2 ℤ[ H ]· fst f x ≡ GroupStr.1g (snd H)) where
  ν : fst G
  ν = ST.∣ With.straight q ∣₂
  module B = GroupStr (snd H)
  Choice : fst H → Type₀
  Choice x = (x ≡ B.1g) ⊎ (x ≡ fst f ν)

  private
    triple : (x : fst G) → fst f (pos 3 ℤ[ G ]· x) ≡ fst f x
    triple x = homPresℤ· f x (pos 3) ∙ cong (fst f x B.·_) (two x) ∙ B.·IdR _

    step : (x : fst H) → Choice x → Choice (fst f ν B.· x)
    step x (inl p) = inr (cong (fst f ν B.·_) p ∙ B.·IdR _)
    step x (inr p) = inl (cong (fst f ν B.·_) (p ∙ sym (B.·IdR _)) ∙ two ν)

    small : (m : ℕ) → Choice (pos m ℤ[ H ]· fst f ν)
    small zero = inl refl
    small (suc m) = step _ (small m)

  abstract
    either : (x : fst G) → T.∥ Choice (fst f x) ∥₁
    either x = T.map (λ { (k , p) → subst Choice (sym
      (sym (triple x) ∙ cong (fst f) p ∙ homPresℤ· f (a q) (pos (fst k))
        ∙ cong (pos (fst k) ℤ[ H ]·_) (triple ST.∣ suspMap 6 q ∣₂
          ∙ cong (fst f) (cong ST.∣_∣₂ (sym (With.to-normal q)))))) (small (fst k)) }) (covers x)

