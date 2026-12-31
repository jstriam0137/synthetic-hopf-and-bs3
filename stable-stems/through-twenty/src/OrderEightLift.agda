{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OrderEightLift where

-- When an order-eight element lifts through a finite group of binary
-- order at most eight, it lifts uniquely to its eight-torsion.
-- The map is then injective on the whole binary subgroup.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fone)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv)
open import StemThree.BoundExhaustion using (exhausts)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (send; Period)
open import BoundedSuspension using (Bounded)
open import BinarySaturation using (Part; module At)
open import BinaryBounds using (Upper)
open import DyadicScale using (doubles)
open import BinarySaturatedMap using (Faithful)
import FullFiniteImage
import BinaryReach
import BinaryInvolutions
open IsGroupHom

module Along {G H : Group₀} (c : Comm G) (f : GroupHom G H)
  (small : Upper {G} 8 c) (finite : Bounded G)
  (y : fst H) (order : Period 8 H y) (live : ¬ Period 4 H y) (hit : isInIm f y) where

  private module E = Torsion G c 8
  private
    module A = GroupStr (snd G)
    module V = BinaryInvolutions.Line {H} y order live
    d : Part G → fst H
    d x = fst f (fst x)

    abstract
      cover : (i : Fin 8) → T.∥ Σ[ x ∈ Part G ] d x ≡ fst V.hom i ∥₁
      cover i = T.map (λ { (v , t , r , p) →
        (pos (fst i) ℤ[ G ]· v , T.∣ r , doubles G r _ ∙
          send {n = 2 ^ r} (Torsion.scale G c (fst i)) v p ∣₁) ,
        homPresℤ· f v (pos (fst i)) ∙ cong (pos (fst i) ℤ[ H ]·_) t })
        (BinaryReach.lift c f 3 y order hit finite)

    module D = FullFiniteImage.At d (isSetΣ A.is-set (λ _ → isProp→isSet T.squash₁))
      (At.bound c 8 small) V.family cover

  abstract
    faithful : Faithful f
    faithful r x p t = cong fst (D.injective (x , T.∣ r , doubles G r x ∙ p ∣₁)
      (A.1g , T.∣ 0 , refl ∣₁) (t ∙ sym (pres1 (snd f))))

    lifts : T.∥ Σ[ x ∈ fst E.group ] fst f (fst x) ≡ y ∥₁
    lifts = T.map (λ { (v , t , r , p) → (v ,
      faithful r _ (send {n = 2 ^ r} E.scale v p)
        (homPresℤ· f v (pos 8) ∙ cong (pos 8 ℤ[ H ]·_) t ∙ order)) , t })
      (BinaryReach.lift c f 3 y order hit finite)

    unique : isProp (Σ[ x ∈ fst E.group ] fst f (fst x) ≡ y)
    unique (x , p) (z , q) = Σ≡Prop (λ _ → GroupStr.is-set (snd H) _ _) (kerGroup≡ E.scale
      (cong fst (D.injective (fst x , T.∣ 3 , doubles G 3 _ ∙ snd x ∣₁)
        (fst z , T.∣ 3 , doubles G 3 _ ∙ snd z ∣₁) (p ∙ sym q))))

  choice : Σ[ x ∈ fst E.group ] fst f (fst x) ≡ y
  choice = T.rec unique (λ v → v) lifts

  generator : fst G
  generator = fst (fst choice)
  private
    abstract
      survives : ¬ Period 4 G generator
      survives p = live (subst (Period 4 H) (snd choice) (send {n = 4} f generator p))

    module B = BinaryInvolutions.Line {E.group} (fst choice)
      (kerGroup≡ E.scale (snd (fst choice))) (λ p → survives (cong fst p))

    list : Fin 8 → Part G
    list i = fst (fst B.hom i) , T.∣ 3 , doubles G 3 _ ∙ snd (fst B.hom i) ∣₁

  chart : GroupEquiv (ℤGroup/ 8) E.group
  chart = BijectionIsoToGroupEquiv (bijIso B.hom B.injective
    (exhausts (small 3) (fst B.hom) (snd B.family)))

  abstract
    marked : fst f (fst (fst (fst chart) fone)) ≡ y
    marked = cong (fst f) (A.·IdR generator) ∙ snd choice

    exponent : (k : ℕ) (u : fst G) → Period (2 ^ k) G u → Period 8 G u
    exponent k u p = T.rec (A.is-set _ _)
      (λ { (i , t) → subst (Period 8 G) (cong fst t) (snd (fst B.hom i)) })
      (exhausts (At.bound c 8 small) list
        (λ {i} {j} t → snd B.family {i} {j} (kerGroup≡ E.scale (cong fst t)))
        (u , T.∣ k , doubles G k u ∙ p ∣₁))
