{-# OPTIONS --safe --cubical --guardedness #-}
module SplitTorsionFactor where

-- A section of a bounded-exponent coordinate with uniquely
-- divisible kernel identifies the entire subgroup of that exponent.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
import ProductLift
open IsGroupHom

module Along {G B : Group₀} (c : Comm G) (f : GroupHom G B) (s : GroupHom B G)
  (sec : (i : fst B) → fst f (fst s i) ≡ i) where
  module A = GroupStr (snd G)
  module D = GroupStr (snd B)
  K = kerGroup f
  inclusion : GroupHom K G
  inclusion = fst , makeIsGroupHom (λ _ _ → refl)

  private
    module Decomp = ProductLift.Split c f s inclusion (λ i p → sym (sec i) ∙ p)
      (λ _ → kerGroup≡ f) snd (λ x p → T.∣ (x , p) , refl ∣₁)
      (λ x → T.∣ fst f x , sec _ ∣₁) using (chart)

  split : GroupEquiv (DirProd B K) G
  split = Decomp.chart

  module At (m : ℕ) (bounded : (i : fst B) → pos m ℤ[ B ]· i ≡ D.1g)
    (cancel : (x : fst G) → isInKer f x → pos m ℤ[ G ]· x ≡ A.1g → x ≡ A.1g) where
    module Tors = Torsion G c m using (group; scale)
    comm : Comm K
    comm u v = kerGroup≡ f (c (fst u) (fst v))
    scale = Torsion.scale K comm m

    private
      test : GroupHom Tors.group B
      test = (λ x → fst f (fst x)) , makeIsGroupHom (λ u v → pres· (snd f) (fst u) (fst v))

      abstract
        section : isSurjective test
        section i = T.∣ (fst s i , sym (homPresℤ· s i (pos m))
          ∙ cong (fst s) (bounded i) ∙ pres1 (snd s)) , sec i ∣₁

        mono : isInjective test
        mono (x , t) p = kerGroup≡ Tors.scale (cancel x p t)

        scale-mono : isInjective scale
        scale-mono (x , t) p = kerGroup≡ f (cancel x t
          (sym (homPresℤ· inclusion (x , t) (pos m)) ∙ cong fst p))

    torsion : GroupEquiv B Tors.group
    torsion = invGroupEquiv (BijectionIsoToGroupEquiv (bijIso test mono section))

    module Divisible (lift : (x : fst G) → isInKer f x →
        T.∥ Σ[ v ∈ fst G ] pos m ℤ[ G ]· v ≡ x ∥₁) where
      private
        abstract
          onto : isSurjective scale
          onto (x , t) = T.map (λ { (v , e) →
            let u = v A.· A.inv (fst s (fst f v))
                z = pres· (snd f) v _ ∙ cong (fst f v D.·_) (presinv (snd f) _
                    ∙ cong D.inv (sec _)) ∙ D.·InvR _
                w = pres· (snd Tors.scale) v _
                  ∙ cong₂ A._·_ e (presinv (snd Tors.scale) _
                    ∙ cong A.inv (sym (homPresℤ· s (fst f v) (pos m))
                       ∙ cong (fst s) (bounded _) ∙ pres1 (snd s)))
                  ∙ cong (x A.·_) (sym (A.·IdL _) ∙ A.·InvR _) ∙ A.·IdR _
            in (u , z) , kerGroup≡ f (homPresℤ· inclusion (u , z) (pos m) ∙ w) }) (lift x t)

      auto : GroupEquiv K K
      auto = BijectionIsoToGroupEquiv (bijIso scale scale-mono onto)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)
open import TwoValueRetraction using (C₂)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import TwoValueRetraction

module Bit {G A : Group₀} (c : Comm G) (f : GroupHom G A) (x : fst G) (y : fst A)
    (value : fst f x ≡ y) (live : ¬ (y ≡ GroupStr.1g (snd A)))
    (twice : pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
    (binary : (v : fst G) → T.∥ isInKer f v ⊎ (fst f v ≡ y) ∥₁)
    (no-two : (v : fst G) → isInKer f v → pos 2 ℤ[ G ]· v ≡ GroupStr.1g (snd G) →
        v ≡ GroupStr.1g (snd G))
    (lift : (v : fst G) → isInKer f v → T.∥ Σ[ u ∈ fst G ] pos 2 ℤ[ G ]· u ≡ v ∥₁) where
  private
    cases : (v : fst G) → T.∥ isInKer f v ⊎ (fst f v ≡ fst f x) ∥₁
    cases v = T.map (Sum.map (λ z → z) (λ t → t ∙ sym value)) (binary v)

  module Test = TwoValueRetraction.At f x twice (λ z → live (sym value ∙ z)) cases
    using (module Axis; evaluation; line; marked; read; section)
  open Test public using (read; section; evaluation; marked; module Axis)

  private
    abstract
      trivial : (v : fst G) → isInKer read v → isInKer f v
      trivial v t = evaluation v ∙ cong (fst Test.line) t ∙ pres1 (snd Test.line)

      two : (c : fst C₂) → pos 2 ℤ[ C₂ ]· c ≡ GroupStr.1g (snd C₂)
      two = ℤ/2-elim {A = λ c → pos 2 ℤ[ C₂ ]· c ≡ GroupStr.1g (snd C₂)} refl refl

  module Decomposition = Along c read Axis.hom section using (module At; K; inclusion; split)
  open Decomposition public using (K; split; inclusion)
  module Binary = Decomposition.At 2 two (λ v t → no-two v (trivial v t))
    using (module Divisible; torsion)
  open Binary public using (torsion)
  module Halves = Binary.Divisible (λ v t → lift v (trivial v t)) using (auto)
  open Halves public using (auto)
