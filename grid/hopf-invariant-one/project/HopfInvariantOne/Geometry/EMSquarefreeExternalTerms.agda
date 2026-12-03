{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMSquarefreeExternalTerms where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; module PlusBis)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Vec.Base as V
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
open import HopfInvariantOne.Algebra.SquarefreeCoalgebraCoefficients using (partition)
import HopfInvariantOne.Geometry.EMSquarefreeCoproduct as C

masks : {l : ℕ} (m : Mask l) → C.Choice m → Mask l × Mask l
masks {zero} tt t = tt , tt
masks {suc l} (false , m) t = (false , masks m t .fst) , (false , masks m t .snd)
masks {suc l} (true , m) (false , t) = (true , masks m t .fst) , (false , masks m t .snd)
masks {suc l} (true , m) (true , t) = (false , masks m t .fst) , (true , masks m t .snd)
partitioned : {l : ℕ} (m : Mask l) (t : C.Choice m) → partition l (masks m t .fst) (masks m t .snd) m ≡ true
partitioned {zero} tt t = refl
partitioned {suc l} (false , m) t = partitioned m t
partitioned {suc l} (true , m) (false , t) = partitioned m t
partitioned {suc l} (true , m) (true , t) = partitioned m t

module At (n : ℕ) where
  module M = C.At n
  open M using (module G; module S; module T)
  module A = Mon.At (G.X × G.X) using (raw; convert; idr; assoc; comm; tag; module P)
  module K = Cartan.Construction (G.X × G.X) using (cupH⁺-source)
  private
    tagged-cup : (p q : ℕ) (x : T.H p) (y : T.H q) → A.tag (p + q) (T.cup p q x y) ≡ A.raw (A.tag p x) (A.tag q y)
    tagged-cup p q x y = cong (A.tag (p + q)) (K.cupH⁺-source p q x y) ∙ sym (A.convert (A.tag p x) (A.tag q y))
  pulled : {l : ℕ} (ks : V.Vec ℕ l) (v : S.family ks) (m : Mask l) (f : G.X × G.X → G.X) → A.P.Class
  pulled ks v m f = A.tag (weight ks m) (coHomFun (weight ks m) f (S.product ks v m))
  tensor : {l : ℕ} (ks : V.Vec ℕ l) (v : S.family ks) (a b : Mask l) → A.P.Class
  tensor ks v a b = A.raw (pulled ks v a fst) (pulled ks v b snd)
  private
    head : {l : ℕ} (k : ℕ) (ks : V.Vec ℕ l) (v : S.family (k V.∷ ks)) (m : Mask l) (f : G.X × G.X → G.X) →
      pulled (k V.∷ ks) v (true , m) f ≡ A.raw (A.tag k (coHomFun k f (v .fst))) (pulled ks (v .snd) m f)
    head k ks v m f = cong (A.tag (k + q)) (natural (v .fst) (S.product ks (v .snd) m))
      ∙ tagged-cup k q (coHomFun k f (v .fst)) (coHomFun q f (S.product ks (v .snd) m))
      where
      q : ℕ
      q = weight ks m
      natural : (x : S.H k) (y : S.H q) → coHomFun (k + q) f (S.cup k q x y) ≡ T.cup k q (coHomFun k f x) (coHomFun q f y)
      natural = ST.elim2 (λ _ _ → ST.isSetPathImplicit) (λ _ _ → refl)
  external : {l : ℕ} (ks : V.Vec ℕ l) (v : S.family ks) (m : Mask l) (t : C.Choice m) →
    A.tag (weight ks m) (M.assigned ks v m t) ≡ tensor ks v (masks m t .fst) (masks m t .snd)
  external V.[] v tt t = sym (A.idr A.P.one)
  external (k V.∷ ks) v (false , m) t = external ks (v .snd) m t
  external (k V.∷ ks) v (true , m) (false , t) = tagged-cup k (weight ks m) _ _
    ∙ cong (A.raw z) (external ks (v .snd) m t) ∙ A.assoc z left right
    ∙ cong (λ u → A.raw u right) (sym (head k ks v (masks m t .fst) fst))
    where
    z left right : A.P.Class
    z = A.tag k (coHomFun k fst (v .fst))
    left = pulled ks (v .snd) (masks m t .fst) fst
    right = pulled ks (v .snd) (masks m t .snd) snd
  external (k V.∷ ks) v (true , m) (true , t) = tagged-cup k (weight ks m) _ _
    ∙ cong (A.raw z) (external ks (v .snd) m t) ∙ A.assoc z left right
    ∙ cong (λ u → A.raw u right) (A.comm z left) ∙ sym (A.assoc left z right)
    ∙ cong (A.raw left) (sym (head k ks v (masks m t .snd) snd))
    where
    z left right : A.P.Class
    z = A.tag k (coHomFun k snd (v .fst))
    left = pulled ks (v .snd) (masks m t .fst) fst
    right = pulled ks (v .snd) (masks m t .snd) snd
  coefficient : (V : AbGroup ℓ-zero) (ρ : (d : ℕ) → AbGroupHom (T.Gr d) V)
    {l : ℕ} (ks : V.Vec ℕ l) (v : S.family ks) (law : M.primitive-family ks v) (m : Mask l) →
    ρ (weight ks m) .fst (coHomFun (weight ks m) G.add (S.product ks v m))
    ≡ C.sum m V (λ t → let z = tensor ks v (masks m t .fst) (masks m t .snd) in ρ (z .fst) .fst (z .snd))
  coefficient V ρ ks v law m = cong (ρ (weight ks m) .fst) (M.coproduct ks v law m)
    ∙ C.sum-hom m (ρ (weight ks m)) (M.assigned ks v m)
    ∙ cong (C.sum m V) (funExt λ t → cong (λ z → ρ (z .fst) .fst (z .snd)) (external ks v m t))
