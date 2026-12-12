{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineRunTwo where

-- Degree ±2 of the first incidence has two consequences. Its
-- suspended bottom map kills doubles, and mod-two classes extend.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (Susp^'; Susp∙; north; south; merid; suspFun; suspFunConst)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; compGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import HopfInvariantOne.Geometry.EMHomotopyEvaluation using (module Coefficients)
open import StemThree.BoundTransfers using (fin-bound; group-equiv-bound)
open import StemSeven.JamesDescent using (module Tiny)
open import StemSeven.EtaPre using (module With)
open import StemSeven.MiddleDegree using (Degree)
open import StemSeven.PairCollapse using (inc)
open import StemSeven.NineRunExcision using (up; compose)
open import StemSeven.NineRunSplit using (under)

K = EM∙ ℤ/2 5
A = S₊∙ 5
D = π'Gr 4 A
G = π'Gr 7 A
unit : fst D
unit = ST.∣ idfun∙ A ∣₂
Two : (S₊ 3 → S₊ 3) → Type₀
Two a = T.∥ Σ[ p ∈ a (ptSn 3) ≡ ptSn 3 ] Degree 2 (a , p) 2 ∥₁

private
  signed : (H : Group₀) (x : fst H) (d : ℤ) →
    pos (abs d) ℤ[ H ]· x ≡ GroupStr.1g (snd H) → d ℤ[ H ]· x ≡ GroupStr.1g (snd H)
  signed H x (pos _) h = h
  signed H x (negsuc n) h = ℤ·-negsuc H n x ∙ cong (GroupStr.inv (snd H)) h ∙ GroupTheory.inv1g H

  positive : (H : Group₀) (x : fst H) (d : ℤ) →
    d ℤ[ H ]· x ≡ GroupStr.1g (snd H) → pos (abs d) ℤ[ H ]· x ≡ GroupStr.1g (snd H)
  positive H x (pos _) h = h
  positive H x (negsuc n) h = sym (GroupTheory.invInv H _)
    ∙ cong (GroupStr.inv (snd H)) (sym (ℤ·-negsuc H n x) ∙ h) ∙ GroupTheory.inv1g H

  abstract
    two-em : (x : π' 5 K) → pos 2 ℤ[ π'Gr 4 K ]· x ≡ 1π' 5
    two-em x = cong (·π' 4 x) (π'-rUnit 4 x) ∙ Tiny.square (π'Gr 4 K)
      (group-equiv-bound (invGroupEquiv
        (compGroupEquiv (GroupIso→GroupEquiv (π'Gr≅πGr 4 K))
          (Coefficients.EM-homotopy-equivalence ℤ/2 3))) (fin-bound 2)) x

  E₃ = suspMapπ'Hom {A = S₊∙ 3} 2
  E₄ = suspMapπ'Hom {A = S₊∙ 4} 3
  module Raise (u : S₊∙ 3 →∙ S₊∙ 3) where
    v : A →∙ A
    v = up 2 (fst u) , refl
    literal : ST.∣ v ∣₂ ≡ fst E₄ (fst E₃ ST.∣ u ∣₂)
    literal = cong ST.∣_∣₂ (cong With.straight (With.to-normal u) ∙ With.to-normal (suspMap 2 u))

  identity : Raise.v (idfun∙ (S₊∙ 3)) ≡ idfun∙ A
  identity k .fst north = north
  identity k .fst south = south
  identity k .fst (merid north i) = merid north i
  identity k .fst (merid south i) = merid south i
  identity k .fst (merid (merid x j) i) = merid (merid x j) i
  identity k .snd = refl

module On (a : S₊ 3 → S₊ 3) (two : Two a) where
  X = Susp∙ (Susp^' 1 (P.cofib a))
  i : A →∙ X
  i = up 2 (inc a) , refl
  v : A →∙ A
  v = up 2 a , refl
  post = π'∘∙Hom 7 i
  H = π'Gr 7 X

  private
    abstract
      raised : T.∥ Degree 4 v 2 ∥₁
      raised = T.map (λ { (p , d , z , e) → d , z , Raise.literal (a , p)
        ∙ cong (fst E₄) (cong (fst E₃) e ∙ homPresℤ· E₃ _ d)
        ∙ homPresℤ· E₄ _ d ∙ cong (d ℤ[ D ]·_)
          (sym (Raise.literal (idfun∙ (S₊∙ 3))) ∙ cong ST.∣_∣₂ identity) }) two

      action : {B : Pointed₀} (g : A →∙ B) (d : ℤ) → ST.∣ v ∣₂ ≡ d ℤ[ D ]· unit →
        ST.∣ g ∘∙ v ∣₂ ≡ d ℤ[ π'Gr 4 B ]· ST.∣ g ∣₂
      action {B} g d p = let t = π'∘∙Hom 4 g in
        cong (fst t) p ∙ homPresℤ· t unit d
          ∙ cong (d ℤ[ π'Gr 4 B ]·_) (cong ST.∣_∣₂ (∘∙-idˡ g))

      bottom : pos 2 ℤ[ π'Gr 4 X ]· ST.∣ i ∣₂ ≡ 1π' 5
      bottom = T.rec (ST.squash₂ _ _) (λ { (d , z , q) →
        cong (λ k → pos k ℤ[ π'Gr 4 X ]· ST.∣ i ∣₂) (sym z)
          ∙ positive (π'Gr 4 X) ST.∣ i ∣₂ d
            (sym (action i d q) ∙ cong ST.∣_∣₂ (constantPointed≡ (i ∘∙ v)
              (sym (compose 2 (inc a) a) ∙ cong (up 2) (funExt (λ x → sym (P.push x)))
                ∙ cong suspFun (suspFunConst (P.inl tt)) ∙ suspFunConst north))) }) raised

      killed : (g : S₊ 5 → typ K) → T.∥ g ∘ fst v ≡ (λ _ → pt K) ∥₁
      killed g = Tr.rec T.squash₁ (λ b → T.rec T.squash₁ (λ { (d , z , p) →
        let u : A →∙ K
            u = g , b
        in T.map (cong fst) (Iso.fun (ST.PathIdTrunc₀Iso {a = u ∘∙ v} {b = const∙ _ _})
          (action u d p ∙ signed (π'Gr 4 K) ST.∣ u ∣₂ d
            (cong (λ k → pos k ℤ[ π'Gr 4 K ]· ST.∣ u ∣₂) z ∙ two-em _))) }) raised)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 4 (isConnectedEM {G' = ℤ/2} 5))
          (g (ptSn 5)) (pt K)))

    extend : (g : S₊ 5 → typ K) → g ∘ fst v ≡ (λ _ → pt K) → P.cofib (fst v) → typ K
    extend g p (P.inl _) = pt K
    extend g p (P.inr x) = g x
    extend g p (P.push x j) = p (~ j) x

  abstract
    twice : (x : fst G) → pos 2 ℤ[ H ]· fst post x ≡ 1π' 8
    twice = ST.elim (λ _ → ST.isSetPathImplicit) λ y →
      T.rec (ST.squash₂ _ _) (λ { (g , q) →
        let t = With.At.by g X in
        cong (λ z → pos 2 ℤ[ H ]· fst post z) (sym (cong ST.∣_∣₂ q))
          ∙ sym (homPresℤ· t ST.∣ i ∣₂ (pos 2)) ∙ cong (fst t) bottom ∙ IsGroupHom.pres1 (snd t) })
      (isConnectedSuc→isSurjection {n = 0} (isConnectedSuspMap 6 3) y)

    extension : (g : S₊ 5 → typ K) → T.∥ Σ[ h ∈ (typ X → typ K) ] h ∘ fst i ≡ g ∥₁
    extension g = let h = under 2 a in T.map
      (λ p → extend g p ∘ fst h , cong (extend g p ∘_) (snd h)) (killed g)

