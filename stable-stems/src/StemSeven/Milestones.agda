{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Milestones where

open import Cubical.Foundations.Prelude

private
  module ParityBound where
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Sigma.Base using (_×_)
    open import Cubical.Data.Nat.Base using (ℕ; _·_)
    open import Cubical.Data.Nat.Mod using (_mod_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
    open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
    open import Cubical.Relation.Nullary.Base using (¬_)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·; homPresℤ·)
    open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
    open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemThree.FiniteFamilyBound using (Bound)
    import StemThree.CyclicPower as Power
    import StemSeven.Translate as Translate
    import StemSeven.LowerBound as Lower

    module Proof (G : Group₀) (comm : (x y : fst G) →
      GroupStr._·_ (snd G) x y ≡ GroupStr._·_ (snd G) y x) where
      module GG = GroupStr (snd G)
      open IsGroupHom
      module Compare (u w : GroupHom G G) (x y : fst G)
        (px : fst u x ≡ fst w x) (py : fst u y ≡ fst w y) where
        open IsGroupHom
        times : (a : fst G) → fst u a ≡ fst w a → (n : ℕ) →
          fst u (pos n ℤ[ G ]· a) ≡ fst w (pos n ℤ[ G ]· a)
        times a p n = homPresℤ· u a (pos n) ∙ cong (pos n ℤ[ G ]·_) p
          ∙ sym (homPresℤ· w a (pos n))
        grid : Fin 8 × Fin 15 → fst G
        grid (i , j) = (pos (15 · fst i) ℤ[ G ]· x) GG.· (pos (fst j) ℤ[ G ]· y)
        abstract
          agree : (p : Fin 8 × Fin 15) → fst u (grid p) ≡ fst w (grid p)
          agree (i , j) = pres· (snd u) (pos (15 · fst i) ℤ[ G ]· x) (pos (fst j) ℤ[ G ]· y)
            ∙ cong₂ GG._·_ (times x px (15 · fst i)) (times y py (fst j))
            ∙ sym (pres· (snd w) (pos (15 · fst i) ℤ[ G ]· x) (pos (fst j) ℤ[ G ]· y))

      sixty : GroupHom G G
      sixty = (pos 60 ℤ[ G ]·_) , makeIsGroupHom
        (ℤ·isHom (pos 60) (Group→AbGroup G comm))

      module On (χ : GroupHom G (ℤGroup/ 2))
        (even : (v : fst G) → fst χ (pos 2 ℤ[ G ]· v) ≡ fzero)
        (x : fst G) (hit : fst χ x ≡ fone)
        (detect : (n : ℕ) → pos n ℤ[ G ]· x ≡ GG.1g → n mod 8 ≡ 0)
        (y : fst G) (vanish : fst χ y ≡ fzero) (period : pos 15 ℤ[ G ]· y ≡ GG.1g)
        (three : ¬ pos 5 ℤ[ G ]· y ≡ GG.1g)
        (five : ¬ pos 3 ℤ[ G ]· y ≡ GG.1g)
        (killed : pos 120 ℤ[ G ]· x ≡ GG.1g) where
          code = Iso-Fin×Fin-Fin· {n = 8} {m = 15}
          module L = Lower.On G x detect y period three five
          z = pos 60 ℤ[ G ]· x
          module W = Power.Generated G z 1 (sym (multiply G x 2 60) ∙ killed)
          read = compGroupHom χ W.hom

          abstract
            on-x : fst sixty x ≡ fst read x
            on-x = sym (cong W.map hit ∙ GG.·IdR z)

            on-y : fst sixty y ≡ fst read y
            on-y = multiply G y 4 15 ∙ cong (pos 4 ℤ[ G ]·_)
              period ∙ rUnitℤ· G (pos 4)
              ∙ sym (cong W.map (vanish))

          module Equal = Compare sixty read x y on-x on-y
          abstract
            all : Bound 240 (fst G) → (v : fst G) → pos 120 ℤ[ G ]· v ≡ GG.1g
            all bd v = multiply G v 60 2
              ∙ Translate.agree {B = G} {C = G} bd L.embedding sixty read (λ i → Equal.agree (Iso.inv code i)) v
              ∙ cong W.map (even v)

private
  module AnyWitness where
    -- Separate the abstract group question from the order of any chosen
    -- map. If 120x were zero, 60 times any grid point would be determined
    -- by its Hopf parity. The translate lemma extends this identity to every
    -- double. All doubles have zero parity.
    import Cubical.Data.Empty
    open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
    open import Cubical.Foundations.HLevels using (isProp×)
    open import Cubical.Data.Sigma.Base using (_×_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'-comm)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·; homPresℤ·)
    open import StemThree.FiniteFamilyBound using (isPropBound)
    open import StemSeven.Reduction using (module GG)
    open import StemSeven.Synthesis public using (Size; Odd; G; Projection; SphereFibre; StableStem)
    open import StemSeven.Assemble public using (Two)
    import StemSeven.Assemble as A
    import StemSeven.Synthesis as S
    import StemSeven.Parity as P
    import StemSeven.PrimePieces as Pieces

    Conditions = Size × T.∥ Odd ∥₁ × T.∥ Two ∥₁

    module On (h : Projection) (s : SphereFibre h) (detect : S.On.Detect h s) where
      private
        module Q = P.On h s
        module R = A.On h s
        module D = S.On.With h s detect
        open R using (x)
        open IsGroupHom
        module IfKilled (killed : pos 120 ℤ[ G ]· x ≡ GG.1g) (o : Odd) where
          module Y = Pieces.Given o
          abstract
            period : pos 15 ℤ[ G ]· Y.c ≡ GG.1g
            period = sym (homPresℤ· P.double Y.b (pos 15)) ∙ cong (fst P.double) Y.period
              ∙ IsGroupHom.pres1 (snd P.double)
            three : pos 5 ℤ[ G ]· Y.c ≡ GG.1g → Cubical.Data.Empty.⊥
            three p = Y.by-three (Q.mono _ (homPresℤ· P.double Y.b (pos 5) ∙ p))
            five : pos 3 ℤ[ G ]· Y.c ≡ GG.1g → Cubical.Data.Empty.⊥
            five p = Y.by-five (Q.mono _ (homPresℤ· P.double Y.b (pos 3) ∙ p))
            all : Size → (v : fst G) → pos 120 ℤ[ G ]· v ≡ GG.1g
            all = ParityBound.Proof.On.all G (π'-comm 14 {A = S₊∙ 9}) P.χ P.twice-zero x Q.hit detect
              Y.c (P.vanishes Y.b) period three five killed

      abstract
        test : Size → Odd → Two → R.Test
        test bd o (v , witness) p = witness (IfKilled.all p o bd v)

        from-data : Size → Odd → Two → StableStem
        from-data bd o t = D.Given.Bounded.Finish.stable o bd (test bd o t)

        criterion : T.∥ StableStem ∥₁ ≃ Conditions
        criterion = propBiimpl→Equiv T.squash₁
          (isProp× (isPropBound 240 _) (isProp× T.squash₁ T.squash₁))
          (λ e → let bd , odd , p = fst D.iff e in bd , odd , T.∣ x , p ∣₁)
          (λ { (bd , odd , t) → T.map2 (from-data bd) odd t })

-- Full archive root. For the short statement see StemSeven.Result.
-- Theorems in On h s before the three conditional modules below
-- require just the supplied map and the mere fibre equivalence.
open import Cubical.Data.Int using (abs)
open import StemSeven.Result public using (Projection; SphereFibre; Stem; StableStem;
  FibreCalculation; K; G; D₇; Odd; Size; OddTests; AtOne)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesThirdStem using (Third; EtaOnto)
open import StemSeven.JamesThirdCell using (Nonzero)
open import StemSeven.FromThree using (Fifteen)
open import StemSeven.OneTwentyFromComparison using (Input)
import StemSeven.JamesThirdStem as ThirdStem
import StemSeven.Eight as Eight
open AnyWitness public using (Conditions; Two)

import StemSeven.JamesLift
import StemSeven.FromThree as Three
import StemSeven.JamesReductionImports
import StemSeven.Result as Result
import StemSeven.Assemble as Assemble
import StemSeven.OneTwentyFromComparison as Fourth
import StemSeven.Lower as Lower

module On (h : Projection) (s : SphereFibre h) where
  open Result.On h s public
  open AnyWitness.On h s (Eight.detect h s) public using ()
    renaming (criterion to independent-criterion; from-data to abstract-group)
  private
    module A = Assemble.On h s
  abstract
    -- Conditional reduction of the last factor of two.
    from-comparison : Input → Test
    from-comparison c = stable-test (Fourth.Given.one-twenty-nonzero c h s)

  module FromSize (bd : Size) (o : Odd) (test : Test) where
    open Given.Bounded.Finish o bd test public

  module FromImage (bd : Lower.Upper) (o : Odd) (test : Test) where
    open FromSize (Lower.On.bound h s bd) o test public

  module FromSpheres (q : Map) (chart : Chart q) (e : Third) (unit : ThirdStem.AtOne q e)
    (eta : EtaOnto) (i : Fifteen) where
    module M = Three.On q chart e unit eta
    open M public using (coefficient)
    module WithCells (nonzero : Nonzero) (degree : abs coefficient ≡ 3) where
      module V = M.Calculation i degree
      upper : Lower.Upper
      upper = V.upper nonzero
      odd : Odd
      odd = V.odd
      -- This variant allows an arbitrary two-primary witness.
      build : Assemble.Two → StableStem
      build = A.Bounded.Build.stable upper odd
      -- The comparison route works directly with the projection.
      module ViaComparison (c : Input) where
        open FromImage upper odd (from-comparison c) public
