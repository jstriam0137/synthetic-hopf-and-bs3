{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableFourKernel where

-- The stable image of the James kernel on 64-torsion has at most
-- four elements. This is the exponent needed to lift 16-torsion.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.FiniteFamilyBound using (ImageBound; image-via)
open import StemThree.GroupImageBound using (kernel-read)
open import SuspensionComposition using (iterate)
open import StableEtaBound using (Stable; module High)
open import StableFourth using (observe)
open import FiveFibre using (James; Agreement)
open import BinaryJamesFour using (source)

module Five = Torsion source (π'-comm 14 {A = S₊∙ 5}) 64

inclusion : GroupHom Five.group source
fst inclusion = fst
snd inclusion = makeIsGroupHom λ _ _ → refl

after = compGroupHom (iterate 15 4 8) High.clean
read = compGroupHom inclusion after

module On (h : James) (p : Agreement h) where
  H = compGroupHom inclusion (BinaryJamesFour.H h)

  abstract
    lift-kernel : (x : fst Five.group) → isInKer H x → isInIm observe (fst read x)
    lift-kernel (x , r) t = T.map (λ { (v , q) → v , cong (fst after) q })
      (BinaryJamesFour.On.desuspend h p 6 x r t)

    bound : ImageBound 4 (kernel-read read H)
    bound = image-via {m = 4} (kernel-read read H) (fst observe)
      (λ { (x , t) → lift-kernel x t }) StableFourth.bound
