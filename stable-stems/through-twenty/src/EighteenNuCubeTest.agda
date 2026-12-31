{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenNuCubeTest where

-- Precomposition by ν² detects the parity of the third stem
-- because its value on ν is the nonzero class ν³. The same
-- detection holds in the double loop space.

open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms

private module LoopRightDivision where
  -- Transfer divisibility in the kernel of right composition
  -- through two suspension-loop adjunctions.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  import StemSeven.EtaPre as Pre
  import AdditiveAdjunction
  import EtaAdjointBoundary
  open IsGroupHom
  open ST using (∣_∣₂)

  module At {m n : ℕ} (X : Pointed₀) (k : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
    group = π'Gr n (Ω (Ω X))
    E = suspMap m k
    test = Pre.With.At.by E X
    private
      module A = AdditiveAdjunction.On.At
      a = compGroupEquiv (GroupIso→GroupEquiv (A.adj X (suc n)))
        (GroupIso→GroupEquiv (A.adj (Ω X) n))
      b = compGroupEquiv (GroupIso→GroupEquiv (A.adj X (suc m)))
        (GroupIso→GroupEquiv (A.adj (Ω X) m))
      G = π'Gr (suc (suc n)) X
      abstract
        down : (x : fst G) → fst (fst b) (fst test x) ≡ ST.map (_∘∙ k) (fst (fst a) x)
        down x = cong (fst (fst (GroupIso→GroupEquiv (A.adj (Ω X) m))))
            (EtaAdjointBoundary.With.down E X x)
          ∙ EtaAdjointBoundary.With.down k (Ω X) _

    abstract
      lift : (r : ℕ) → ((y : fst G) → isInKer test y → Σ[ x ∈ fst G ] pos r ℤ[ G ]· x ≡ y) →
        (g : S₊∙ (suc n) →∙ Ω (Ω X)) → ∣ g ∘∙ k ∣₂ ≡ 1π' (suc m) →
        T.∥ Σ[ x ∈ fst group ] pos r ℤ[ group ]· x ≡ ∣ g ∣₂ ∥₁
      lift r divide g p =
        let y = invEq (fst a) ∣ g ∣₂
            q = secEq (fst a) ∣ g ∣₂
            t = sym (retEq (fst b) (fst test y)) ∙ cong (invEq (fst b))
              (down y ∙ cong (ST.map (_∘∙ k)) q ∙ p ∙ sym (pres1 (snd b))) ∙ retEq (fst b) _
            x , l = divide y t
        in T.∣ fst (fst a) x , sym (homPresℤ· (GroupEquiv→GroupHom a) x (pos r))
          ∙ cong (fst (fst a)) l ∙ q ∣₁

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Range using (module Stem)
open import LowProducts using (ν)
open import StemSeven.Cyclic120 using (module Chart)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspensionComposition using (iterate; module Post)
open import ReadSuspensions using (on-map)
open import MuProduct using (Nine; ν³; cube-axis)
open import MuClassification using (exists)
open import NineClassification using (stable)
open import SplitKernel using (a₁)
open import EighteenTenLine using (two)
import CyclicImageParity

open IsGroupHom
open ST using (∣_∣₂)

k = ν 15 ∘∙ ν 18
module D = LoopRightDivision.At (S₊∙ 19) k
private
  V = π'Gr 21 (S₊∙ 19)
  c = π'-comm 20 {A = S₊∙ 19}
  e = third-stem 14
  module A = Chart 23 V e
  up = iterate 19 10 8
  u = fst up ν³
  r = fst (Stem.stabilize 9 8)

  abstract
    live : ¬ (u ≡ 1π' 28)
    live p = T.rec Empty.isProp⊥ (λ k → fzero≠fone {k = 0}
      (cong fst (sym (retEq (fst (stable k)) _)
        ∙ cong (invEq (fst (stable k))) (pres1 (snd (stable k)) ∙ sym q ∙ sym (cube-axis k))
        ∙ retEq (fst (stable k)) a₁))) exists
      where
      q : ν³ ≡ 1π' 20
      q = sym (retEq r ν³) ∙ cong (invEq r) (p ∙ sym (pres1 (snd up))) ∙ retEq r _

    twice : suspMap 26 (suspMap 25 k) ≡ ν 17 ∘∙ ν 20
    twice = cong (suspMap 26) (suspend-composite-at 22 25 (ν 15) (ν 18))
      ∙ suspend-composite-at 23 26 (ν 16) (ν 19)

    value : fst D.test A.generator ≡ u
    value = cong (fst D.test) (third-stem-at-one 14)
      ∙ cong (fst (π'∘∙Hom 27 (ν 14))) (cong ∣_∣₂ twice
        ∙ cong (fst (π'∘∙Hom 27 (ν 17))) (sym (on-map 19 16 8 (ν 12)))
        ∙ sym (Post.natural 19 16 13 (ν 9) 8 ∣ ν 12 ∣₂))
      ∙ sym (Post.natural 19 13 10 (ν 6) 8 ∣ ν 9 ∘∙ ν 12 ∣₂)

  module Test = CyclicImageParity.Test c D.test A.generator (two _) (λ p → live (sym value ∙ p))

abstract
  cube : fst D.test ∣ ν 14 ∣₂ ≡ u
  cube = cong (fst D.test) (sym (third-stem-at-one 14)) ∙ value

  divide : (x : fst V) → isInKer D.test x → Σ[ z ∈ fst V ] pos 2 ℤ[ V ]· z ≡ x
  divide x = Test.even x (fst (invEq (fst e) x)) (A.generates x)

  detects : (g : S₊∙ 20 →∙ Ω (Ω (S₊∙ 19))) → ∣ g ∘∙ k ∣₂ ≡ 1π' 26 →
    T.∥ Σ[ x ∈ fst D.group ] pos 2 ℤ[ D.group ]· x ≡ ∣ g ∣₂ ∥₁
  detects = D.lift 2 divide
