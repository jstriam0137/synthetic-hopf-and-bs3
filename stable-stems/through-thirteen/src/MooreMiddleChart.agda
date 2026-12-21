{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreMiddleChart where

-- The fibre over zero of the middle-cell projection has a preferred
-- cyclic coordinate. Its high bit records the residual iε translation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isMono→isInjective; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemThree.CyclicPower using (module Generated)
open import CyclicTests using (module Test)
open import StableStems.SixthRange using (module At)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import MooreEta using (G)
open import StemEight using (module Cone)
open import MooreEtaCell using (Target)
open import MooreEtaCellDouble using (root; shift; twice; four; live)
open import MooreEtaCellExtension using (top; projects; ν²)
open import MooreMiddleCell using (middle; vanishes)
open import MooreMiddleKernel using (both)
open IsGroupHom

Fibre = kerGroup middle

private
  module P = GroupStr (snd (π'Gr 19 (S₊∙ 14)))
  module Q = GroupStr (snd G)
  module A = GroupStr (snd Target)
  module Axis = Generated Target root 3 four
  module U = Test.For 3 (2 , tt) (2 , tt) tt Axis.hom
    (λ h → live (sym twice ∙ h)) (λ h → live (sym twice ∙ h))

  r : isInKer middle root
  r = vanishes Cone.Vν

  fib : GroupHom (ℤGroup/ 4) Fibre
  fst fib k = Axis.map k ,
    homPresℤ· middle root (pos (fst k)) ∙ cong (pos (fst k) ℤ[ G ]·_) r
      ∙ rUnitℤ· G (pos (fst k))
  snd fib = makeIsGroupHom λ k l → kerGroup≡ middle (pres· (snd Axis.hom) k l)

  abstract
    base : (z : fst Target) → isInKer middle z → isInKer top z → isInIm Axis.hom z
    base z h p = T.map (Sum.rec (λ q → (0 , tt) , sym q)
        (λ q → (2 , tt) , twice ∙ sym q)) (both z p h)

    over : (z : fst Target) → isInKer middle z → fst top z ≡ ν² → isInIm Axis.hom z
    over z h p = T.map (Sum.rec
      (λ q → (1 , tt) , cong (root A.·_) (sym q) ∙ restore)
      (λ q → (3 , tt) , cong (root A.·_) (twice ∙ sym q) ∙ restore))
      (both w top-null middle-null)
      where
      w : fst Target
      w = A.inv root A.· z
      restore : root A.· w ≡ z
      restore = A.·Assoc root (A.inv root) z ∙ cong (A._· z) (A.·InvR root) ∙ A.·IdL z
      top-null : isInKer top w
      top-null = pres· (snd top) (A.inv root) z ∙ cong₂ P._·_
         (presinv (snd top) root) (p ∙ sym projects) ∙ P.·InvL (fst top root)
      middle-null : isInKer middle w
      middle-null = pres· (snd middle) (A.inv root) z ∙ cong₂ Q._·_
         (presinv (snd middle) root) (h ∙ sym r) ∙ Q.·InvL (fst middle root)

    cover : isSurjective fib
    cover (z , h) = T.map (λ { (k , p) → k , kerGroup≡ middle p })
      (T.rec T.squash₁ (Sum.rec (base z h) (over z h)) (At.two-classes 6 (fst top z)))

chart : GroupEquiv (ℤGroup/ 4) Fibre
chart = BijectionIsoToGroupEquiv (bijIso fib
  (isMono→isInjective fib (λ {x} {y} p → U.mono {x} {y} (cong fst p))) cover)

read : fst Fibre → Fin 4
read = invEq (fst chart)

abstract
  one : (h : isInKer middle root) → read (root , h) ≡ (1 , tt)
  one h = cong read (kerGroup≡ middle (sym (A.·IdR root))) ∙ retEq (fst chart) (1 , tt)

  two : (h : isInKer middle shift) → read (shift , h) ≡ (2 , tt)
  two h = cong read (kerGroup≡ middle (sym twice)) ∙ retEq (fst chart) (2 , tt)
