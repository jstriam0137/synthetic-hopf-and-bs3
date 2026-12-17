{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaTwoFibre where

-- The two axes remain distinct in the fibre of ΩS³ → ΩS⁵.
-- Its comparison kernel admits three successive halves. After
-- lifting through the Hopf fibration, the 72-period at S⁵
-- annihilates nine times this difference.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; botᵣIso; bot□)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SevenFibreHopf using (module Adj)
open import TenthSuspensions using (A)
open import JamesOddLower using (period)
open import HopfLiftDesuspension using (lift-over-sphere)
open import SuspensionComposition using (iterate)
open import ThreeByThree using (send; Period)
import JamesTest
import JamesColumnFourteen as Column
import NineJamesDetection as Detection
import JamesConnectivity as C
import HopfFaithful
open IsGroupHom

post = π'∘∙Hom 12 HopfMap
E = suspMapπ'Hom {A = S₊∙ 2} 12
next = compGroupHom post E
rise = iterate 12 2 2

private
  module L = Adj (S₊∙ 2) 12
  module R = Adj (S₊∙ 4) 13
  module N = GroupStr (snd (A 3))
  module M = GroupStr (snd (A 5))
  nine = Torsion.scale (A 5) (π'-comm 13 {A = S₊∙ 5}) 9
  test = compGroupHom rise nine

  abstract
    onto : isSurjective post
    onto = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      let (u , e) = lift-over-sphere 10 f in T.∣ ST.∣ u ∣₂ , cong ST.∣_∣₂ e ∣₁

    fixes : (x : fst (A 3)) → Period 2 (A 3) x → fst test x ≡ fst rise x
    fixes x p = cong (fst nine) (sym (M.·IdR _)) ∙ snd (inverse 2 1 9 4 refl)
      (A 5) _ (send rise x p)

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module D = Column.On h p
  module F = D.F
  module G = D.G
  K = π'Gr 12 F.fib
  include = compGroupHom post (G.A→B 12)
  d = compGroupHom R.down (F.B→fib 12)
  private
    module J = GroupStr (snd K)
    module V = Detection.For G.fib (C.On.connected-four h p)
    W = π'Gr 12 G.fib
    half = V.halves 10 D.acyclic
    project = G.fib→A 12
    mono = isInjective→isMono post (HopfFaithful.At.injective 11)

    abstract
      eight : (x : fst W) → T.∥ Σ[ v ∈ fst W ] pos 8 ℤ[ W ]· v ≡ x ∥₁
      eight x = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁ (λ { (w , q) →
        T.map (λ { (u , r) → u , multiply W u 2 4 ∙ cong (pos 2 ℤ[ W ]·_)
          (multiply W u 2 2 ∙ cong (pos 2 ℤ[ W ]·_) r ∙ q) ∙ t }) (half w) }) (half v) }) (half x)

      deep : (x : fst (A 3)) → isInKer include x →
        T.∥ Σ[ u ∈ fst (A 3) ] pos 8 ℤ[ A 3 ]· u ≡ x ∥₁
      deep x z = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁ (λ { (w , q) →
        T.map (λ { (u , r) → u , mono {pos 8 ℤ[ A 3 ]· u} {x}
          (homPresℤ· post u (pos 8) ∙ cong (pos 8 ℤ[ π'Gr 12 (S₊∙ 2) ]·_) r
            ∙ sym (homPresℤ· project w (pos 8)) ∙ cong (fst project) q ∙ t) })
          (onto (fst project w)) }) (eight v) }) (G.Ker-A→B⊂Im-fib→A 12 (fst post x) z)

      vanishes : (x : fst (A 3)) → isInKer include x → isInKer test x
      vanishes x e = T.rec (M.is-set _ _) (λ { (v , t) →
        cong (fst nine) (cong (fst rise) (sym t) ∙ homPresℤ· rise v (pos 8))
          ∙ sym (multiply (A 5) (fst rise v) 9 8) ∙ period (fst rise v) }) (deep x e)

      triangle : (x : π' 13 (S₊∙ 2)) →
        fst L.up (fst (F.fib→A 12) (fst (G.A→B 12) x)) ≡ fst E x
      triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
        (cong (Iso.fun (botᵣIso {A = S₊∙ 2} 13))
          (→∙Homogeneous≡ (isHomogeneousPath _ _) refl) ∙ sym (bot□ {A = S₊∙ 2} 12 f))

  abstract
    reflect : (x : fst (A 3)) → Period 2 (A 3) x → isInKer include x → isInKer rise x
    reflect x p z = sym (fixes x p) ∙ vanishes x z

    agree : (x y : fst (A 3)) → Period 2 (A 3) x → Period 2 (A 3) y →
      fst include x ≡ fst include y → fst rise x ≡ fst rise y
    agree x y a b e = sym (fixes x a) ∙ GroupTheory.·CancelR (A 5) (M.inv (fst test y))
      (cong (fst test x M.·_) (sym (presinv (snd test) y))
        ∙ sym (pres· (snd test) x (N.inv y))
        ∙ vanishes _ (pres· (snd include) x (N.inv y) ∙ cong₂ J._·_ e (presinv (snd include) y) ∙ J.·InvR _)
        ∙ sym (M.·InvR _)) ∙ fixes y b

    incoming : (x : fst (A 3)) → isInKer next x → isInIm d (fst include x)
    incoming x z = T.map (λ { (v , t) → fst R.up v , cong (fst (F.B→fib 12))
      (Iso.ret (fst R.adj) v) ∙ t })
      (F.Ker-fib→A⊂Im-B→fib 12 (fst include x)
        (sym (Iso.ret (fst L.adj) (fst (F.fib→A 12) (fst include x)))
          ∙ cong (fst L.down) (triangle (fst post x) ∙ z) ∙ pres1 (snd L.down)))
