{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMSquarefreeRepresentatives where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_<_; ¬-<-zero; zero-<suc)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.Empty as Empty
import Cubical.Data.Vec.Base as V
import Cubical.Data.Vec.Properties as VP
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
import Cubical.Cohomology.EilenbergMacLane.CupProduct
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul)
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon
import HopfInvariantOne.Geometry.AdmissibleWordSuspension as WordRep
import HopfInvariantOne.Geometry.EMAdmissibleCobarWeights as W
import HopfInvariantOne.Geometry.EMSquarefreeCoproduct as Sqr
import HopfInvariantOne.Geometry.ExternalCupNormalizedUnit as UnitEntry
import HopfInvariantOne.Serre.AdmissibleCobarHilbert as Hilbert

module On (X : Type₀) where
  module S = Sqr.On X using (H; family; product; cup)
  module N = UnitEntry.At X ℤ/2Ring using (Normal)
  Rep : Mon.At.P.Class X → Type₀
  Rep (p , a) = Σ[ f ∈ (X → EM ℤ/2 p) ] ST.∣ f ∣₂ ≡ a
  power : ∀ r v → Rep v → Rep (Mon.At.power X r v)
  power zero v exists = (λ _ → fone) , refl
  power (suc r) (p , x) (f , e) = (λ z → Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = p} {m = q} (f z) (g z)) ,
    cong₂ (Cubical.Cohomology.EilenbergMacLane.CupProduct._⌣_ {G'' = ℤ/2Ring} {A = X} {n = p} {m = q}) e eq
    where
    q = Mon.At.power X r (p , x) .fst
    g = power r (p , x) (f , e) .fst
    eq = power r (p , x) (f , e) .snd
  Family : ∀ {l} (ks : V.Vec ℕ l) → S.family ks → Type₀
  Family V.[] v = Unit
  Family (p V.∷ ks) (x , xs) = Rep (p , x) × Family ks xs
  marked : ∀ {l} (ks : V.Vec ℕ l) (xs : S.family ks) → Family ks xs → (m : Mask l) → Rep (weight ks m , S.product ks xs m)
  marked V.[] xs vs tt = (λ _ → fone) , refl
  marked (p V.∷ ks) (x , xs) (v , vs) (false , m) = marked ks xs vs m
  marked (p V.∷ ks) (x , xs) ((f , e) , vs) (true , m) = (λ z → mul p q (f z) (g z)) , cong₂ (S.cup p q) e eq
    where
    q = weight ks m
    g = marked ks xs vs m .fst
    eq = marked ks xs vs m .snd
  normalized : ∀ {l} (ks : V.Vec ℕ l) (xs : S.family ks) (vs : Family ks xs) → ((i : F.Fin l) → 0 < V.lookup i ks) →
    (m : Mask l) → N.Normal (weight ks m) (marked ks xs vs m .fst)
  normalized V.[] xs vs ps tt = refl
  normalized (k V.∷ ks) xs vs ps (false , m) = normalized ks (xs .snd) (vs .snd) (λ i → ps (F.suc i)) m
  normalized (zero V.∷ ks) xs vs ps (true , m) = Empty.rec (¬-<-zero (ps F.zero))
  normalized (suc k V.∷ ks) xs vs ps (true , m) = tt

module At (k D : ℕ) where
  module H = W.At k D
  module C = H.C
  module M = On H.W.X
  module L = Hilbert.At k D using (lookup-weight)
  private
    word : (w : Word) → M.Rep (H.W.U.generator w)
    word w = subst M.Rep (WordRep.word-underlying w id-class) ((WordRep.word w id-class .snd .fst) , refl)
      where
      id-class : WordRep.MapClass (EM∙ ℤ/2 H.Fd.n)
      id-class = H.Fd.n , id∙ (EM∙ ℤ/2 H.Fd.n)
    base : ∀ {l} (ls : V.Vec C.Letter l) → M.Family (C.degrees ls) (C.classes ls)
    base V.[] = tt
    base (((w , _) , r) V.∷ zs) = M.power (twoPower r) (H.W.U.generator w) (word w) , base zs
    Data : V.Vec ℕ H.Fd.count → Type₀
    Data ks = Σ (C.S.family ks) (H.M.M.primitive-family ks)
    chosen : M.Family H.H.weights H.classes
    chosen = transport (λ j → M.Family (H.weights j)
      (subst-filler Data H.weights (C.classes H.letters , C.primitives H.letters) j .fst)) (base H.letters)
  abstract
    generator : (m : Mask H.Fd.count) → M.Rep (weight H.H.weights m , C.S.product H.H.weights H.classes m)
    generator = M.marked H.H.weights H.classes chosen
    normalized : (m : Mask H.Fd.count) → M.N.Normal (weight H.H.weights m) (generator m .fst)
    normalized = M.normalized H.H.weights H.classes chosen (λ i → subst (0 <_) (sym (L.lookup-weight i)) zero-<suc)
