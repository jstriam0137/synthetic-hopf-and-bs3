{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreTodaRaise where

private
  module MooreTodaThree where
    -- Interpret the fixed Moore-pair calculation of the seventh stem
    -- as a Toda bracket in the loop space of S³.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣIso)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.FromThree using (S)
    open import StemSeven.SixKernel using (E)
    open import StemSeven.SphereAction using (module Read)
    open import StemSeven.ThirdExtension using (d3)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import MarkedSeventh using (seventh-stem)
    open import UnstableClient using (six-injective)
    open import SevenFibreHopf using (module Adj)
    open import HigherStems.ScalarComposition using (source-degree)
    import StemSeven.PrimaryAssembly as Assembly
    import StemSeven.ThirdWitness as W
    import StemSeven.FixedThird as F
    import StemSeven.ThirdMap as M
    import TodaIndeterminacy
    import BetaResidue as R

    private
      open IsGroupHom
      module A = Adj (S₊∙ 2) 4
      module B = Adj (S₊∙ 2) 8
      module C = Chart 239 R.G (seventh-stem 0)

    abstract
      -- In π₁₆(S⁹) the kernel of 80 is exactly the image of 3.
      nonzero : (g : fst S) → ¬ (pos 5120 ℤ[ S ]· g ≡ 1π' 10) →
        ¬ isInKer R.read (fst E g)
      nonzero g nz e = nz (multiply S g 64 80
        ∙ cong (pos 64 ℤ[ S ]·_) (six-injective _ (homPresℤ· E g (pos 80) ∙ e))
        ∙ rUnitℤ· S (pos 64))

      indivisible : (g : fst S) → ¬ (pos 5120 ℤ[ S ]· g ≡ 1π' 10) →
        (x : fst R.G) → ¬ (pos 3 ℤ[ R.G ]· x ≡ fst E g)
      indivisible g nz x p = nonzero g nz (cong (fst R.read) (sym p)
        ∙ sym (multiply R.G x 80 3) ∙ C.period x)

    module At (a : S₊∙ 6 →∙ S₊∙ 3) (ma : ST.∣ a ∣₂ ≡ W.element)
      (h : S₊∙ 8 →∙ S₊∙ 5) (top : ST.∣ h ∣₂ ≡ fst F.α) where
      f = Iso.inv (botᵣIso {A = S₊∙ 2} 5) a
      module I = TodaIndeterminacy.Spheres f d3 h
      open I.K public using (Member; Candidate)
      private
        module J = I.Triple

        abstract
          bottom : fst A.up ST.∣ f ∣₂ ≡ W.element
          bottom = cong ST.∣_∣₂ (Iso.sec (botᵣIso {A = S₊∙ 2} 5) a) ∙ ma

          left : ST.∣ f ∘∙ d3 ∣₂ ≡ 1π' 5
          left = source-degree 4 3 f ∙ sym (Iso.ret (fst A.adj) _)
            ∙ cong (fst A.down) (homPresℤ· A.up ST.∣ f ∣₂ (pos 3)
              ∙ cong (pos 3 ℤ[ W.G ]·_) bottom ∙ W.period) ∙ pres1 (snd A.down)

          right : ST.∣ d3 ∘∙ h ∣₂ ≡ 1π' 8
          right = M.scale d3 (pos 3) StemSeven.ThirdExtension.degree ST.∣ h ∣₂
            ∙ cong (pos 3 ℤ[ M.G ]·_) top ∙ fst (snd F.α)

          pair : (p : J.Left) (q : J.Right) → F.Pair
          pair p q = (fst (J.extension p) , Read.pointed 4 f ∙ bottom) ,
            (J.coextension q , cong ST.∣_∣₂ (J.lift q) ∙ cong (fst M.step) top)

          compute : (p : J.Left) (q : J.Right) →
            Assembly.α₃ ≡ pos 5120 ℤ[ S ]· fst B.up (J.value p q)
          compute p q = Assembly.Choice.evaluate (pair p q)
            ∙ cong (pos 5120 ℤ[ S ]·_) (Read.pointed 8 (J.extension p ∘∙ J.coextension q))

      abstract
        exists : T.∥ Candidate ∥₁
        exists = I.K.from-null-classes left right

        mark : (x : fst (π'Gr 8 (Ω (S₊∙ 3)))) → Member x →
          Assembly.α₃ ≡ pos 5120 ℤ[ S ]· fst B.up x
        mark x p = T.rec (GroupStr.is-set (snd S) _ _) (λ { (u , v , e) →
          compute u v ∙ cong (λ z → pos 5120 ℤ[ S ]· fst B.up z) e })
          (transport (sym (I.agree x)) p)

-- The two outer factors are exact order-three classes. Their signs
-- depend on the orientation of the low Moore-pair construction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣIso)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.FromThree using (S)
open import StemSeven.SixKernel using (E)
open import StemSeven.ThirdExtension using (d3)
open import SevenFibreHopf using (module Adj)
open import HigherStems.ScalarComposition using (degree)
open import SuspensionComposition using (raise)
import StemSeven.PrimaryAssembly as Assembly
import StemSeven.ThirdWitness as W
import StemSeven.FixedThird as F
import HigherStems.Toda as Toda
import HigherStems.TodaNullVariation as Variation
private module Moore = MooreTodaThree
import TodaRaise
import BetaResidue as R

Factor = Σ[ a ∈ (S₊∙ 6 →∙ S₊∙ 3) ] ST.∣ a ∣₂ ≡ W.element
Right = Σ[ h ∈ (S₊∙ 8 →∙ S₊∙ 5) ] ST.∣ h ∣₂ ≡ fst F.α

abstract
  factors : T.∥ Factor × Right ∥₁
  factors = T.map2 _,_ (ST.elim {B = λ x → T.∥ Σ[ f ∈ (S₊∙ 6 →∙ S₊∙ 3) ] ST.∣ f ∣₂ ≡ x ∥₁} (λ x → isProp→isSet T.squash₁)
    (λ f → T.∣ f , refl ∣₁) W.element) (ST.elim {B = λ x → T.∥ Σ[ f ∈ (S₊∙ 8 →∙ S₊∙ 5) ] ST.∣ f ∣₂ ≡ x ∥₁} (λ x → isProp→isSet T.squash₁)
    (λ h → T.∣ h , refl ∣₁) (fst F.α))

module At (a₀ : Factor) (b₀ : Right) where
  a = fst a₀
  b = fst b₀
  left = raise 5 2 6 a
  right = raise 7 4 7 b
  module Three = Toda.Bracket a (degree 5 3) (suspMap 7 b)
  module Nine = Toda.Bracket left (degree 11 3) right
  private
    open IsGroupHom
    module V = GroupStr (snd S)
    module B = Adj (S₊∙ 2) 8
    module M = Moore.At a (snd a₀) b (snd b₀)
    a' = Iso.fun (botᵣIso {A = S₊∙ 2} 5) M.f
    module L = Variation.SameLeftClass a' a (degree 5 3) (suspMap 7 b)
    module D = TodaRaise.Loops (S₊∙ 2) 3 M.f b
    module U = TodaRaise.Twice 3 a (suspMap 7 b)
    module Y = TodaRaise.Twice 3 (raise 5 2 2 a) (raise 7 4 3 b)
    module Z = TodaRaise.Twice 3 (raise 5 2 4 a) (raise 7 4 5 b)

    abstract
      down : (x : fst (π'Gr 8 (Ω (S₊∙ 3)))) → M.Member x →
        Three.Member (V.inv (fst B.up x))
      down x p = L.member (cong ST.∣_∣₂ (Iso.sec (botᵣIso {A = S₊∙ 2} 5) a)) _ (D.send x p)

  Seed = Σ[ g ∈ fst S ] Three.Member g × (¬ (pos 5120 ℤ[ S ]· g ≡ 1π' 10))

  abstract
    exists : T.∥ Seed ∥₁
    exists = T.map (λ { (x , p) → V.inv (fst B.up x) , down x p ,
      λ q → Assembly.α₃-nonzero (M.mark x p
        ∙ cong (pos 5120 ℤ[ S ]·_) (sym (GroupTheory.invInv S (fst B.up x)))
        ∙ presinv (snd scale) _ ∙ cong V.inv q ∙ GroupTheory.inv1g S) }) M.exists
      where
      open import Cubical.Homotopy.Group.Base using (π'-comm)
      open import Cubical.Algebra.Group.Morphisms using (GroupHom)
      scale : GroupHom S S
      scale = Torsion.scale S (π'-comm 8 {A = S₊∙ 3}) 5120

    send : (g : fst S) → Three.Member g → Nine.Member (fst E g)
    send g p = Z.send _ (Y.send _ (U.send g p))

    detected : T.∥ Σ[ x ∈ fst R.G ] Nine.Member x × (¬ isInKer R.read x) ∥₁
    detected = T.map (λ { (g , p , q) → fst E g , send g p , Moore.nonzero g q }) exists
