{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.Real.CarrierFaceEvaluation where

-- Restrict the actual factory section to the faces of a single input cell.
-- Source and ambient naturality compare that restriction with a reading
-- whose target is the solid output rectangle at the chosen cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Hopf.Spheres.Index
open import Hopf.Geometry.GridUnitPrincipalCarriers using (left)
import Hopf.Geometry.GridMultiplicationData as Data
import Hopf.Carriers.FiniteGridCarrier as Finite
import Hopf.Carriers.FiniteGridCarrierGeometry as Geometry
import Hopf.Cochains.UniformGridMultiplication as Factory
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation15 as Reader
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.BoundedVertex as Vertex

module Construction (a : AlgebraCase) (algebra : Finite.At.Data a) (X : Type₀) where
  module D = Data.Construction a
  module G = Geometry.Construction a algebra
  module F = Factory.Carrier a algebra X
  module C = Core.Construction D.AmbientInput D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank
  module V = Vertex.Construction D.AmbientInput D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank
  module R = Reader.Construction D.AmbientInput D.AmbientInput
    D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank D.ambient-face-refl
    D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank G.T G.propT G.inside X
  module M = R.Solid F.solid using (source15; ambientPair15; keep15; read15)

  module Face (p : D.AmbientInput) (vp : D.ValidInput p) where
    faces : C.Region
    faces q = D.AmbientFace q p

    valid : (q : D.AmbientInput) → faces q → D.ValidInput q
    valid q h = D.valid-input-down h vp

    intoBox : R.Image faces (G.T p)
    intoBox q h r v = fst v , G.F.monotone {p = q} {q = p} h (snd r) (snd v)

    intoAxis = G.image p vp
    direct : R.Image faces F.targetRegion
    direct q h = G.image q (valid q h)
    throughBox : R.Image faces F.targetRegion
    throughBox q h r v = intoAxis r (intoBox q h r v)

    sameImage : direct ≡ throughBox
    sameImage = funExt λ q → funExt λ h → funExt λ r → funExt λ v →
      F.A.axis-boundary-prop left r _ _

    module Selected (s : F.TargetSection) (x : X)
      (local : C.const9 (G.T p) x ≡ C.res9 intoAxis s) where
      abstract
        onFaces : C.res15 valid (F.sectionReader s) ≡ C.const15 faces x
        onFaces = M.source15 F.model {U = faces} {V = D.ValidInput} valid
            F.targetRegion (F.A.axis-boundary-prop left) G.image s
          ∙ cong (λ im → M.read15 F.model faces F.targetRegion (F.A.axis-boundary-prop left) im s) sameImage
          ∙ sym (cong (λ pair → fst pair s)
              (M.ambientPair15 F.model faces {V = G.T p} {W = F.targetRegion}
                (G.propT p) (F.A.axis-boundary-prop left) intoAxis intoBox))
          ∙ cong (M.read15 F.model faces (G.T p) (G.propT p) intoBox) (sym local)
          ∙ sym (M.keep15 F.model faces (G.T p) (G.propT p) intoBox x)

    module AtVertex (rp : D.ambient-rank p ≡ 0) (t : D.AmbientInput)
      (rt : D.ambient-rank t ≡ 0) (w : C.Certificate (G.T p) t) where
      module Input = V.At D.ValidInput p rp valid X
      module Faces = V.At faces p rp (λ q h → h) X
      module Output = V.At F.targetRegion t rt (C.mapCertificate intoAxis w) X
      module Box = V.At (G.T p) t rt w X

      abstract
        readVertex : (s : F.TargetSection) →
          Input.evaluate15 (F.sectionReader s) ≡ Output.evaluate9 s
        readVertex s =
          cong Faces.evaluate15 (Selected.onFaces s (Output.evaluate9 s)
            (Box.constantEvaluation9 (F.solid p) (C.res9 intoAxis s)))
