{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.HopfFiveOrient where

-- The test can be applied to any representative of the cone and
-- any input class. Its odd part is additive and Hopfα generates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import Cubical.Homotopy.HopfInvariant.Base using (Hopfα-Iso; Hopfα-Iso-α)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; rUnitℤ·ℤ)
open import StemSeven.Projection using (Projection)
open import StemSeven.FiveReduction using (T)
open import StemSeven.FiveExponent using (conn)
open import StemSeven.OddFiveOperation using (Operation)
import StemSeven.OddFiveOperation as Q
import StemSeven.HopfLoopPower as HP
import StemSeven.HopfFiveTest as Test

module Along (X : Type₀) where
  open Q.On X public using (B; apply; module H)
  Distinguishes : (q : Operation) (x : coHom 8 X) → Type₀
  Distinguishes q x = ¬ apply q x ≡ apply q (-ₕ x)
  Exists = PT.∥ Σ[ q ∈ Operation ] Σ[ x ∈ coHom 8 X ] Distinguishes q x ∥₁

private
  module Read (A : Group₀) (e : GroupIso A ℤGroup) (α : fst A)
    (eq : Iso.fun (fst e) α ≡ pos 1) where
    measure : GroupHom A ℤGroup
    measure = GroupIso→GroupHom e
    ev = fst measure
    abstract
      coordinate : (x : fst A) → x ≡ ev x ℤ[ A ]· α
      coordinate x = sym (Iso.ret (fst e) x) ∙ cong (Iso.inv (fst e)) (sym (rUnitℤ·ℤ (ev x))
        ∙ cong (ev x ℤ[ ℤGroup ]·_) (sym eq)
        ∙ sym (homPresℤ· measure α (ev x))) ∙ Iso.ret (fst e) _

      all : (B : Group₀) (f : GroupHom A B) → fst f α ≡ GroupStr.1g (snd B) →
        (x : fst A) → fst f x ≡ GroupStr.1g (snd B)
      all B f z x = cong (fst f) (coordinate x)
        ∙ homPresℤ· f α (ev x) ∙ cong (ev x ℤ[ B ]·_) z ∙ rUnitℤ· B (ev x)

module On (h : Projection) where
  open Test.On h using (C; α; Witness; Difference)
  open Along C
  private
    module R = Read (coHomGr 8 C) (Hopfα-Iso 6 h) α (Hopfα-Iso-α 6 h)
    module Based (q : Operation) (b : q (0ₖ 8) ≡ refl) where
      module O = Q.On.Based C (q , b)
      op = HP.Action.operation 8 T (fst O.odd) O.additive C
      abstract
        force : (x : coHom 8 C) → Distinguishes q x → Difference q
        force x nz p = nz (O.detect x (R.all B op (O.compare α
          ∙ cong (H._· (H.inv (apply q (-ₕ α)))) p ∙ H.·InvR _) x))

  abstract
    witness : Exists → Witness
    witness = PT.map λ { (q , x , nz) → q , λ p → Tr.rec isProp⊥
      (λ b → Based.force q b x nz p)
      (fst (isConnectedSubtr 1 15 (isConnectedPath 16 conn (q (0ₖ 8)) refl))) }

    along : {X : Type₀} → X ≡ C → Along.Exists X → Witness
    along p e = witness (subst Along.Exists p e)
